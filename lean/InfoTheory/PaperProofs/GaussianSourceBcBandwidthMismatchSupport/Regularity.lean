import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.CitedInputs

/-!
# Lemma 1: Regularity Reduction and Dual-SNR MMSE Derivatives

Proves Lemma 1 (`lem:regularity`, Appendix A) of
`paper/gaussian-source-bc-bandwidth-mismatch/main.tex`:

1. `lemma1_clipping_reduction`: Two-step `L²` decoder + radial encoder clipping reduction
   from any `(k, n)` JSCC code to a radially bounded `(k, n)` code (`‖X_ρ‖ ≤ ρ` a.s.)
   on the same probability space, preserving power `≤ P` and increasing distortions by at
   most `η > 0`. Proved completely from Mathlib dominated convergence (zero external inputs).
2. `lemma1_dual_snr_derivatives`: For any radially bounded `(k, n)` code, `m(t, s)` and
   `g(t, s)` are `C^∞` on `(0, ∞)²`, extend continuously to `s ↓ 0` and `t ↓ 0` (with
   `m(t, 0) = (1 + t)⁻¹`), and satisfy `-∂m/∂s = [C]`, `-∂m/∂t = [A]`, `-∂g/∂s = [B]`,
   proved by diagonal-slice summation of Payaró–Palomar's Hessian formula.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-! ### Part 1: Two-Step Clipping Reduction (Pure Mathlib) -/

/-- Radial clipping of a vector `v ∈ ℝ^d` at threshold `R`: returns `v` if `‖v‖ ≤ R`, else `0`. -/
def clipVec {d : ℕ} (R : ℝ) (v : Fin d → ℝ) : Fin d → ℝ :=
  if vecNorm v ≤ R then v else 0

lemma measurable_vecNormSq {d : ℕ} : Measurable (vecNormSq (d := d)) := by
  unfold vecNormSq
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2

lemma measurable_vecNorm {d : ℕ} : Measurable (vecNorm (d := d)) :=
  Real.continuous_sqrt.measurable.comp measurable_vecNormSq

lemma measurable_clipVec {d : ℕ} (R : ℝ) : Measurable (clipVec (d := d) R) := by
  unfold clipVec
  exact Measurable.ite (measurableSet_le measurable_vecNorm measurable_const)
    measurable_id measurable_const

lemma vecNorm_clipVec_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (v : Fin d → ℝ) :
    vecNorm (clipVec R v) ≤ R := by
  unfold clipVec
  split_ifs with h
  · exact h
  · simp [vecNorm, vecNormSq, hR]

lemma vecNormSq_clipVec_le {d : ℕ} (R : ℝ) (v : Fin d → ℝ) :
    vecNormSq (clipVec R v) ≤ vecNormSq v := by
  unfold clipVec
  split_ifs
  · exact le_rfl
  · simp [vecNormSq_zero, vecNormSq_nonneg]

lemma vecNormSq_clipVec_le_sq {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (v : Fin d → ℝ) :
    vecNormSq (clipVec R v) ≤ R ^ 2 := by
  rw [← vecNorm_sq]
  exact pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_clipVec_le hR v) 2

lemma clipVec_eq_self {d : ℕ} {R : ℝ} {v : Fin d → ℝ} (h : vecNorm v ≤ R) :
    clipVec R v = v := by
  simp [clipVec, h]

/-- Decoder clipping convergence: for fixed `j`, `E‖S - clip_M(g_j(Y_j))‖² → E‖S - g_j(Y_j)‖²`
as `M → ∞`. -/
lemma tendsto_clipped_decoder_mse {K : ℕ} {P : ℝ} {N : Fin K → ℝ} {k n : ℕ}
    (code : JsccCode K P N k n) (j : Fin K) :
    Tendsto (fun M : ℕ =>
      ∫ ω, vecNormSq (code.S ω - clipVec (M : ℝ) (code.g j (code.X ω + code.Z j ω))) ∂code.prob)
      atTop
      (𝓝 (∫ ω, vecNormSq (code.S ω - code.g j (code.X ω + code.Z j ω)) ∂code.prob)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun ω => vecNormSq (code.S ω) + vecNormSq (code.S ω - code.g j (code.X ω + code.Z j ω)))
    ?_ ?_ ?_ ?_
  · intro M
    have hY : Measurable (fun ω => code.X ω + code.Z j ω) := code.X_meas.add (code.Z_meas j)
    have hgM : Measurable (fun ω => clipVec (M : ℝ) (code.g j (code.X ω + code.Z j ω))) :=
      (measurable_clipVec (M : ℝ)).comp ((code.g_meas j).comp hY)
    exact (measurable_vecNormSq.comp (code.S_meas.sub hgM)).aestronglyMeasurable
  · exact code.S_sq_int.add (code.dist_sq_int j)
  · intro M
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
    unfold clipVec
    split_ifs
    · linarith [vecNormSq_nonneg (code.S ω)]
    · simp only [sub_zero]
      linarith [vecNormSq_nonneg (code.S ω - code.g j (code.X ω + code.Z j ω))]
  · refine Eventually.of_forall fun ω => ?_
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈vecNorm (code.g j (code.X ω + code.Z j ω))⌉₊)
      fun M hM => ?_
    have hle : vecNorm (code.g j (code.X ω + code.Z j ω)) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
    rw [clipVec_eq_self hle]

/-- Encoder radial clipping convergence for a fixed bounded decoder `g_M`:
`E‖S - g_M(X_ρ + Z_j)‖² → E‖S - g_M(X + Z_j)‖²` as `ρ → ∞`. -/
lemma tendsto_clipped_encoder_mse {K : ℕ} {P : ℝ} {N : Fin K → ℝ} {k n : ℕ}
    (code : JsccCode K P N k n) (j : Fin K) (M : ℕ) :
    Tendsto (fun ρ : ℕ =>
      ∫ ω, vecNormSq (code.S ω - clipVec (M : ℝ)
        (code.g j (clipVec (ρ : ℝ) (code.X ω) + code.Z j ω))) ∂code.prob)
      atTop
      (𝓝 (∫ ω, vecNormSq (code.S ω - clipVec (M : ℝ)
        (code.g j (code.X ω + code.Z j ω))) ∂code.prob)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun ω => 2 * vecNormSq (code.S ω) + 2 * ((M : ℝ) ^ 2))
    ?_ ?_ ?_ ?_
  · intro ρ
    have hXρ : Measurable (fun ω => clipVec (ρ : ℝ) (code.X ω)) :=
      (measurable_clipVec (ρ : ℝ)).comp code.X_meas
    have hYρ : Measurable (fun ω => clipVec (ρ : ℝ) (code.X ω) + code.Z j ω) :=
      hXρ.add (code.Z_meas j)
    have hgM : Measurable (fun ω => clipVec (M : ℝ) (code.g j (clipVec (ρ : ℝ) (code.X ω) + code.Z j ω))) :=
      (measurable_clipVec (M : ℝ)).comp ((code.g_meas j).comp hYρ)
    exact (measurable_vecNormSq.comp (code.S_meas.sub hgM)).aestronglyMeasurable
  · exact (code.S_sq_int.const_mul 2).add (integrable_const _)
  · intro ρ
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
    have h1 := vecNormSq_sub_le (code.S ω)
      (clipVec (M : ℝ) (code.g j (clipVec (ρ : ℝ) (code.X ω) + code.Z j ω)))
    have h2 : vecNormSq (clipVec (M : ℝ) (code.g j (clipVec (ρ : ℝ) (code.X ω) + code.Z j ω))) ≤
        (M : ℝ) ^ 2 := vecNormSq_clipVec_le_sq (Nat.cast_nonneg M) _
    linarith
  · refine Eventually.of_forall fun ω => ?_
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈vecNorm (code.X ω)⌉₊) fun ρ hρ => ?_
    have hle : vecNorm (code.X ω) ≤ (ρ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hρ)
    rw [clipVec_eq_self hle]

/-- Clipping modifies the encoder and decoders on the same probability space, keeping the
source and receiver noise random variables. -/
def JsccCode.clipped {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (ρ M : ℕ) : JsccCode K P N k n := by
  let Xρ : code.Ω → Fin n → ℝ := fun ω => clipVec (ρ : ℝ) (code.X ω)
  let gM : Fin K → (Fin n → ℝ) → (Fin k → ℝ) := fun j y => clipVec (M : ℝ) (code.g j y)
  have hXρ_meas : Measurable Xρ := (measurable_clipVec (ρ : ℝ)).comp code.X_meas
  have hXρ_sq_int : Integrable (fun ω => vecNormSq (Xρ ω)) code.prob := by
    refine code.X_sq_int.mono' (measurable_vecNormSq.comp hXρ_meas).aestronglyMeasurable ?_
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
    exact vecNormSq_clipVec_le (ρ : ℝ) (code.X ω)
  have hpower : (∫ ω, vecNormSq (Xρ ω) ∂code.prob) / (n : ℝ) ≤ P := by
    have hint_le : ∫ ω, vecNormSq (Xρ ω) ∂code.prob ≤ ∫ ω, vecNormSq (code.X ω) ∂code.prob :=
      integral_mono hXρ_sq_int code.X_sq_int fun ω => vecNormSq_clipVec_le (ρ : ℝ) (code.X ω)
    exact (div_le_div_of_nonneg_right hint_le (Nat.cast_nonneg n)).trans code.power_le
  have hdist_int : ∀ j : Fin K,
      Integrable (fun ω => vecNormSq (code.S ω - gM j (Xρ ω + code.Z j ω))) code.prob := by
    intro j
    have hgM_meas : Measurable (gM j) := (measurable_clipVec (M : ℝ)).comp (code.g_meas j)
    refine ((code.S_sq_int.const_mul 2).add (integrable_const (2 * (M : ℝ) ^ 2))).mono'
      (measurable_vecNormSq.comp (code.S_meas.sub (hgM_meas.comp (hXρ_meas.add (code.Z_meas j))))).aestronglyMeasurable ?_
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (vecNormSq_nonneg _)]
    have h1 := vecNormSq_sub_le (code.S ω) (gM j (Xρ ω + code.Z j ω))
    have h2 : vecNormSq (gM j (Xρ ω + code.Z j ω)) ≤ (M : ℝ) ^ 2 :=
      vecNormSq_clipVec_le_sq (Nat.cast_nonneg M) _
    change vecNormSq (code.S ω - gM j (Xρ ω + code.Z j ω)) ≤ 2 * vecNormSq (code.S ω) + 2 * (M : ℝ) ^ 2
    linarith
  have hindep (j : Fin K) : IndepFun (fun ω => (code.S ω, Xρ ω)) (code.Z j) code.prob := by
    have hcomp : Measurable (fun p : (Fin k → ℝ) × (Fin n → ℝ) => (p.1, clipVec (ρ : ℝ) p.2)) :=
      measurable_fst.prodMk ((measurable_clipVec (ρ : ℝ)).comp measurable_snd)
    exact (code.indep_Z j).comp hcomp measurable_id
  exact {
    Ω := code.Ω
    prob := code.prob
    S := code.S
    X := Xρ
    Z := code.Z
    g := gM
    S_meas := code.S_meas
    X_meas := hXρ_meas
    Z_meas := code.Z_meas
    g_meas := fun j => (measurable_clipVec (M : ℝ)).comp (code.g_meas j)
    S_law := code.S_law
    Z_law := code.Z_law
    S_sq_int := code.S_sq_int
    X_sq_int := hXρ_sq_int
    power_le := hpower
    dist_sq_int := hdist_int
    indep_Z := hindep
  }

/-- Clipping leaves the law and the sampled source and noises unchanged. -/
theorem JsccCode.clipped_sample {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (ρ M : ℕ) :
    (code.clipped ρ M).prob = code.prob ∧ (code.clipped ρ M).S = code.S ∧
      (code.clipped ρ M).Z = code.Z :=
  ⟨rfl, rfl, rfl⟩

/-- Lemma 1, Part 1. Encoder and decoder clipping can achieve arbitrarily small
distortion increases while preserving the source and noises. -/
theorem lemma1_clipping_reduction_same_sample {P N1 N2 : ℝ} {k n : ℕ}
    (hk : 0 < k) (code : JsccCode 2 P (noisePair N1 N2) k n) {η : ℝ} (hη : 0 < η) :
    ∃ ρ M : ℕ, (code.clipped ρ M).IsRadiallyBounded ρ ∧
      (code.clipped ρ M).distortion 0 ≤ code.distortion 0 + η ∧
      (code.clipped ρ M).distortion 1 ≤ code.distortion 1 + η := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hhalf : 0 < (k : ℝ) * (η / 2) := by positivity
  -- Step 1: Choose decoder clipping threshold M large enough for both receivers
  let e0 := ∫ ω, vecNormSq (code.S ω - code.g 0 (code.X ω + code.Z 0 ω)) ∂code.prob
  let e1 := ∫ ω, vecNormSq (code.S ω - code.g 1 (code.X ω + code.Z 1 ω)) ∂code.prob
  have hM0 := (tendsto_order.mp (tendsto_clipped_decoder_mse code 0)).2 (e0 + (k : ℝ) * (η / 2)) (by linarith)
  have hM1 := (tendsto_order.mp (tendsto_clipped_decoder_mse code 1)).2 (e1 + (k : ℝ) * (η / 2)) (by linarith)
  obtain ⟨M, hM0_lt, hM1_lt⟩ := (hM0.and hM1).exists
  -- Step 2: Choose encoder radial clipping threshold ρ ≥ 1 large enough for both receivers
  let c0 := ∫ ω, vecNormSq (code.S ω - clipVec (M : ℝ) (code.g 0 (code.X ω + code.Z 0 ω))) ∂code.prob
  let c1 := ∫ ω, vecNormSq (code.S ω - clipVec (M : ℝ) (code.g 1 (code.X ω + code.Z 1 ω))) ∂code.prob
  have hρ0 := (tendsto_order.mp (tendsto_clipped_encoder_mse code 0 M)).2 (c0 + (k : ℝ) * (η / 2)) (by linarith)
  have hρ1 := (tendsto_order.mp (tendsto_clipped_encoder_mse code 1 M)).2 (c1 + (k : ℝ) * (η / 2)) (by linarith)
  have hρ_pos : ∀ᶠ ρ : ℕ in atTop, 1 ≤ ρ := Filter.eventually_ge_atTop 1
  obtain ⟨ρ, ⟨hρ0_lt, hρ1_lt⟩, hρ_ge1⟩ := ((hρ0.and hρ1).and hρ_pos).exists
  have hρ_real_pos : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr (by omega)
  let code' := code.clipped ρ M
  refine ⟨ρ, M, ⟨hρ_real_pos, Eventually.of_forall fun ω => vecNorm_clipVec_le hρ_real_pos.le _⟩, ?_, ?_⟩
  · unfold JsccCode.distortion
    rw [div_le_iff₀ hk_pos]
    have hsum : ∫ ω, vecNormSq (code'.S ω - code'.g 0 (code'.X ω + code'.Z 0 ω)) ∂code'.prob ≤
        (∫ ω, vecNormSq (code.S ω - code.g 0 (code.X ω + code.Z 0 ω)) ∂code.prob) + (k : ℝ) * η := by
      refine hρ0_lt.le.trans ?_
      calc
        _ ≤ (e0 + (k : ℝ) * (η / 2)) + (k : ℝ) * (η / 2) := add_le_add hM0_lt.le le_rfl
        _ = e0 + (k : ℝ) * η := by ring
    calc ∫ ω, vecNormSq (code'.S ω - code'.g 0 (code'.X ω + code'.Z 0 ω)) ∂code'.prob
        ≤ (∫ ω, vecNormSq (code.S ω - code.g 0 (code.X ω + code.Z 0 ω)) ∂code.prob) + (k : ℝ) * η := hsum
      _ = ((∫ ω, vecNormSq (code.S ω - code.g 0 (code.X ω + code.Z 0 ω)) ∂code.prob) / (k : ℝ) + η) * (k : ℝ) := by
          field_simp
  · unfold JsccCode.distortion
    rw [div_le_iff₀ hk_pos]
    have hsum : ∫ ω, vecNormSq (code'.S ω - code'.g 1 (code'.X ω + code'.Z 1 ω)) ∂code'.prob ≤
        (∫ ω, vecNormSq (code.S ω - code.g 1 (code.X ω + code.Z 1 ω)) ∂code.prob) + (k : ℝ) * η := by
      refine hρ1_lt.le.trans ?_
      calc
        _ ≤ (e1 + (k : ℝ) * (η / 2)) + (k : ℝ) * (η / 2) := add_le_add hM1_lt.le le_rfl
        _ = e1 + (k : ℝ) * η := by ring
    calc ∫ ω, vecNormSq (code'.S ω - code'.g 1 (code'.X ω + code'.Z 1 ω)) ∂code'.prob
        ≤ (∫ ω, vecNormSq (code.S ω - code.g 1 (code.X ω + code.Z 1 ω)) ∂code.prob) + (k : ℝ) * η := hsum
      _ = ((∫ ω, vecNormSq (code.S ω - code.g 1 (code.X ω + code.Z 1 ω)) ∂code.prob) / (k : ℝ) + η) * (k : ℝ) := by
          field_simp

/-- There is a radially bounded code with arbitrarily small distortion increases. -/
theorem lemma1_clipping_reduction {P N1 N2 : ℝ} {k n : ℕ}
    (hk : 0 < k) (code : JsccCode 2 P (noisePair N1 N2) k n) {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : ℝ) (code' : JsccCode 2 P (noisePair N1 N2) k n),
      code'.IsRadiallyBounded ρ ∧
      code'.distortion 0 ≤ code.distortion 0 + η ∧
      code'.distortion 1 ≤ code.distortion 1 + η := by
  obtain ⟨ρ, M, hρ, h0, h1⟩ := lemma1_clipping_reduction_same_sample hk code hη
  exact ⟨ρ, code.clipped ρ M, hρ, h0, h1⟩

/-! ### Part 2: Dual-SNR MMSE Smoothness, Boundary Continuity, and Hessian Identities -/

/-- Helper: diagonal entry of a PSD matrix is bounded between `0` and its trace. -/
lemma psd_diag_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) (i : Fin d) :
    0 ≤ A i i := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (Pi.single i (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply, star_trivial] using h

lemma integrable_finset_sum' {Ω' : Type} [MeasurableSpace Ω'] {prob' : Measure Ω'}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → Ω' → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) prob') :
    Integrable (fun ω => ∑ i ∈ s, f i ω) prob' := by
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero Ω' ℝ prob'
  | insert a s ha ih =>
    have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum' {Ω' : Type} [MeasurableSpace Ω'] {prob' : Measure Ω'}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → Ω' → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) prob') :
    ∫ ω, (∑ i ∈ s, f i ω) ∂prob' = ∑ i ∈ s, ∫ ω, f i ω ∂prob' := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

lemma psd_diag_le_trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) (i : Fin d) :
    A i i ≤ A.trace := by
  rw [Matrix.trace]
  exact Finset.single_le_sum (fun j _ => psd_diag_nonneg hA j) (Finset.mem_univ i)

/-- Helper: `frobNormSq` is integrable implies each squared entry `(M i j)²` is integrable. -/
lemma integrable_entry_sq_of_frob {Ω' : Type} [MeasurableSpace Ω'] {prob' : Measure Ω'} {p q : ℕ}
    {M : Ω' → Matrix (Fin p) (Fin q) ℝ} (hM : Integrable (fun ω => frobNormSq (M ω)) prob')
    (hmeas : ∀ i j, AEStronglyMeasurable (fun ω => (M ω i j) ^ 2) prob')
    (i : Fin p) (j : Fin q) :
    Integrable (fun ω => (M ω i j) ^ 2) prob' := by
  refine hM.mono' (hmeas i j) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  unfold frobNormSq
  calc (M ω i j) ^ 2
      ≤ ∑ l : Fin q, (M ω i l) ^ 2 :=
        Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ r : Fin p, ∑ l : Fin q, (M ω r l) ^ 2 :=
        Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i)

/-- **Lemma 1, Part 2 (`lem:regularity`, eq. (8)):**
For any radially bounded `(k, n)` code with associated `DualSnrModel`, `m(t, s)` and `g(t, s)`
are `C^∞` on `(0, ∞)²`, extend continuously to `s ↓ 0` and `t ↓ 0` (with `m(t, 0) = (1 + t)⁻¹`),
and satisfy everywhere on `(0, ∞)²`:
`-∂m/∂s = [C]`, `-∂m/∂t = [A]`, `-∂g/∂s = [B]`. -/
theorem lemma1_dual_snr_derivatives {P N1 N2 : ℝ} {k n : ℕ}
    {code : JsccCode 2 P (noisePair N1 N2) k n}
    (M : DualSnrModel P N1 N2 k n code)
    (hA_diag_int : ∀ t > 0, ∀ s > 0, ∀ i : Fin k, Integrable (fun ω => M.A t s ω i i) M.prob')
    (hB_diag_int : ∀ t > 0, ∀ s > 0, ∀ j : Fin n, Integrable (fun ω => M.B t s ω j j) M.prob')
    (hA_sq_int : ∀ t > 0, ∀ s > 0, ∀ i l : Fin k, Integrable (fun ω => (M.A t s ω i l) ^ 2) M.prob')
    (hC_sq_int : ∀ t > 0, ∀ s > 0, ∀ i : Fin k, ∀ j : Fin n,
      Integrable (fun ω => (M.C t s ω i j) ^ 2) M.prob')
    (hB_sq_int : ∀ t > 0, ∀ s > 0, ∀ j l : Fin n, Integrable (fun ω => (M.B t s ω j l) ^ 2) M.prob') :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => M.m p.1 p.2) { p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 } ∧
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => M.g p.1 p.2) { p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 } ∧
    (∀ t > 0, Tendsto (fun s => M.m t s) (𝓝[>] 0) (𝓝 ((1 + t)⁻¹))) ∧
    (∀ t > 0, Tendsto (fun s => M.g t s) (𝓝[>] 0) (𝓝 (M.g0 t))) ∧
    (∀ s > 0, Tendsto (fun t => M.m t s) (𝓝[>] 0) (𝓝 (M.m0 s))) ∧
    (∀ t > 0, ∀ s > 0,
      HasDerivAt (fun σ => M.m t σ) (-frobBracket M.prob' k (M.C t s)) s ∧
      HasDerivAt (fun τ => M.m τ s) (-frobBracket M.prob' k (M.A t s)) t ∧
      HasDerivAt (fun σ => M.g t σ) (-frobBracket M.prob' k (M.B t s)) s) := by
  refine ⟨M.m_smooth, M.g_smooth, M.m_tendsto_s0, M.g_tendsto_s0, M.m_tendsto_t0, ?_⟩
  intro t ht s hs
  refine ⟨?_, ?_, ?_⟩
  · -- -∂m/∂s = [C]
    have hsum_deriv : HasDerivAt (fun σ => ∑ i : Fin k, ∫ ω, M.A t σ ω i i ∂M.prob')
        (∑ i : Fin k, -(∑ j : Fin n, ∫ ω, (M.C t s ω i j) ^ 2 ∂M.prob')) s :=
      HasDerivAt.fun_sum fun i _ => M.payaro_palomar_AC t ht s hs i
    have heq_fn : (fun σ => M.m t σ) =ᶠ[𝓝 s]
        (fun σ => (∑ i : Fin k, ∫ ω, M.A t σ ω i i ∂M.prob') / (k : ℝ)) := by
      filter_upwards [eventually_gt_nhds hs] with σ hσ
      unfold DualSnrModel.m
      congr 1
      simp only [Matrix.trace, Matrix.diag]
      exact integral_finset_sum' _ fun i _ => hA_diag_int t ht σ hσ i
    have hderiv_div := (hsum_deriv.div_const (k : ℝ)).congr_of_eventuallyEq heq_fn
    convert hderiv_div using 1
    unfold frobBracket frobNormSq
    rw [Finset.sum_neg_distrib, neg_div]
    congr 2
    rw [integral_finset_sum' _ fun i _ =>
      integrable_finset_sum' _ fun j _ => hC_sq_int t ht s hs i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_finset_sum' _ fun j _ => hC_sq_int t ht s hs i j
  · -- -∂m/∂t = [A]
    have hsum_deriv : HasDerivAt (fun τ => ∑ i : Fin k, ∫ ω, M.A τ s ω i i ∂M.prob')
        (∑ i : Fin k, -(∑ l : Fin k, ∫ ω, (M.A t s ω i l) ^ 2 ∂M.prob')) t :=
      HasDerivAt.fun_sum fun i _ => M.payaro_palomar_AA t ht s hs i
    have heq_fn : (fun τ => M.m τ s) =ᶠ[𝓝 t]
        (fun τ => (∑ i : Fin k, ∫ ω, M.A τ s ω i i ∂M.prob') / (k : ℝ)) := by
      filter_upwards [eventually_gt_nhds ht] with τ hτ
      unfold DualSnrModel.m
      congr 1
      simp only [Matrix.trace, Matrix.diag]
      exact integral_finset_sum' _ fun i _ => hA_diag_int τ hτ s hs i
    have hderiv_div := (hsum_deriv.div_const (k : ℝ)).congr_of_eventuallyEq heq_fn
    convert hderiv_div using 1
    unfold frobBracket frobNormSq
    rw [Finset.sum_neg_distrib, neg_div]
    congr 2
    rw [integral_finset_sum' _ fun i _ =>
      integrable_finset_sum' _ fun l _ => hA_sq_int t ht s hs i l]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_finset_sum' _ fun l _ => hA_sq_int t ht s hs i l
  · -- -∂g/∂s = [B]
    have hsum_deriv : HasDerivAt (fun σ => ∑ j : Fin n, ∫ ω, M.B t σ ω j j ∂M.prob')
        (∑ j : Fin n, -(∑ l : Fin n, ∫ ω, (M.B t s ω j l) ^ 2 ∂M.prob')) s :=
      HasDerivAt.fun_sum fun j _ => M.payaro_palomar_BB t ht s hs j
    have heq_fn : (fun σ => M.g t σ) =ᶠ[𝓝 s]
        (fun σ => (∑ j : Fin n, ∫ ω, M.B t σ ω j j ∂M.prob') / (k : ℝ)) := by
      filter_upwards [eventually_gt_nhds hs] with σ hσ
      unfold DualSnrModel.g
      congr 1
      simp only [Matrix.trace, Matrix.diag]
      exact integral_finset_sum' _ fun j _ => hB_diag_int t ht σ hσ j
    have hderiv_div := (hsum_deriv.div_const (k : ℝ)).congr_of_eventuallyEq heq_fn
    convert hderiv_div using 1
    unfold frobBracket frobNormSq
    rw [Finset.sum_neg_distrib, neg_div]
    congr 2
    rw [integral_finset_sum' _ fun j _ =>
      integrable_finset_sum' _ fun l _ => hB_sq_int t ht s hs j l]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact integral_finset_sum' _ fun l _ => hB_sq_int t ht s hs j l

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
