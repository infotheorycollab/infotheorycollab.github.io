import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Theorem3RankDeficient
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Lemma2States
import Mathlib.Analysis.Matrix.Normed

/-! Uniform local SDPI on the support of the channel output.

The resolvent integral is continuous jointly in the reference and the
direction wherever the reference is positive definite. A strict upper
bound on the quadratic-form ratio therefore persists for nearby references,
uniformly over the compact sphere of traceless Hermitian directions. We
integrate that inequality along the entire segment between the states. -/

open scoped Matrix Matrix.Norms.Elementwise ComplexOrder Topology
open InfoTheory InfoTheory.Bridge MeasureTheory Filter Set

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
noncomputable section

private abbrev Sq (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

private def segment {d : ℕ} (A B : Sq d) (t : ℝ) : Sq d :=
  ((1-t : ℝ) : ℂ) • A + (t : ℂ) • B

private def resolventForm {d : ℕ} (p : (Sq d × Sq d) × ℝ) : ℝ :=
  let R := (segment 1 p.1.1 p.2)⁻¹
  (p.1.2 * R * p.1.2 * R).trace.re

private def bkmForm {d : ℕ} (p : Sq d × Sq d) : ℝ :=
  ∫ t in (0 : ℝ)..1, resolventForm (p,t)

private lemma bkmForm_eq {d : ℕ} {A X : Sq d} (hA : A.PosDef) (hX : X.IsHermitian) :
    bkmForm (A,X) = petzPrimalNormSq bkmMean A hA X :=
  bkm_resolvent_trace_integral hA hX

private lemma resolvent_cont {d : ℕ} (p : (Sq d × Sq d) × ℝ)
    (h : (segment 1 p.1.1 p.2).det ≠ 0) : ContinuousAt resolventForm p := by
  have hR : ContinuousAt (fun z : (Sq d × Sq d) × ℝ => (segment 1 z.1.1 z.2)⁻¹) p := by
    have hi : ContinuousAt Ring.inverse (segment 1 p.1.1 p.2).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ h
    have hs : ContinuousAt (fun z : (Sq d × Sq d) × ℝ => segment 1 z.1.1 z.2) p := by
      unfold segment
      fun_prop
    exact (continuousAt_matrix_inv _ hi).comp (x := p) (f := fun z : (Sq d × Sq d) × ℝ => segment 1 z.1.1 z.2) hs
  have hX : ContinuousAt (fun z : (Sq d × Sq d) × ℝ => z.1.2) p := by fun_prop
  exact Complex.continuous_re.continuousAt.comp
    ((continuous_id.matrix_trace.continuousAt).comp (((hX.mul hR).mul hX).mul hR))

private lemma bkmForm_cont {d : ℕ} (p : Sq d × Sq d) (h : p.1.PosDef) :
    ContinuousAt bkmForm p := by
  let good := fun (q : Sq d × Sq d) (t : ℝ) => (segment 1 q.1 t).det ≠ 0
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : good p t :=
    posDef_det_ne_zero (line_posDef h Matrix.PosDef.one ht.1 ht.2)
  have hint (q : Sq d × Sq d) (hq : ∀ t ∈ Icc (0 : ℝ) 1, good q t) :
      IntervalIntegrable (fun t => resolventForm (q,t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    intro t ht
    exact ((resolvent_cont (q,t) (hq t ht)).comp
      (f := fun x => (q,x)) (by fun_prop)).continuousWithinAt
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hnear : ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc (0 : ℝ) 1,
      good q t ∧ dist (resolventForm (q,t)) (resolventForm (p,t)) < ε/2 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc := resolvent_cont (p,t) (hp t ht)
    have hc' : ContinuousAt (fun z : (Sq d × Sq d) × ℝ => resolventForm (p,z.2)) (p,t) :=
      hc.comp (f := fun z : (Sq d × Sq d) × ℝ => (p,z.2)) (x := (p,t)) (by fun_prop)
    have hd : ContinuousAt (fun z : (Sq d × Sq d) × ℝ =>
        dist (resolventForm z) (resolventForm (p,z.2))) (p,t) :=
      hc.dist hc'
    have he : ContinuousAt (fun z : (Sq d × Sq d) × ℝ =>
        (segment 1 z.1.1 z.2).det) (p,t) := by unfold segment; fun_prop
    exact (he.eventually_ne (hp t ht)).and (hd.eventually (gt_mem_nhds
      (by simpa using half_pos hε)))
  filter_upwards [hnear] with q hq
  unfold bkmForm
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint q (fun t ht => (hq t ht).1)) (hint p hp)]
  have hb : ‖∫ t in (0 : ℝ)..1, (resolventForm (q,t) - resolventForm (p,t))‖ ≤
      ε/2 * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [← dist_eq_norm]
    exact (hq t ⟨ht.1.le,ht.2⟩).2.le
  simpa [Real.norm_eq_abs] using lt_of_le_of_lt hb (by simpa using half_lt_self hε)

private lemma channel_cont {d e : ℕ} (N : QuantumChannel d e) :
    Continuous N.applyMat := by
  unfold QuantumChannel.applyMat
  apply continuous_finsetSum
  intro i _
  exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

private def tangents (d : ℕ) : Set (Sq d) :=
  Metric.sphere 0 1 ∩ ({X | X.IsHermitian} ∩ {X | X.trace = 0})

private lemma tangents_compact (d : ℕ) : IsCompact (tangents d) :=
  (isCompact_sphere (0 : Sq d) 1).inter_right
    (Matrix.isClosed_setOfPred_isHermitian.inter
      (isClosed_eq continuous_id.matrix_trace continuous_const))

private lemma bkm_strict {d e : ℕ} (N : QuantumChannel d e) {A : Sq d}
    (hA : A.PosDef) (hB : (N.applyMat A).PosDef)
    {c : ℝ} (hc : etaChiSq bkmMean N A hA hB < c)
    (X : Sq d) (hX : X.IsHermitian) (htr : X.trace = 0) (hne : X ≠ 0) :
    bkmForm (N.applyMat A,N.applyMat X) < c * bkmForm (A,X) := by
  rw [bkmForm_eq hB (applyMat_isHermitian N hX), bkmForm_eq hA hX]
  apply (div_lt_iff₀ (petzPrimalNormSq_pos_of_ne_zero bkmMean hA hne)).mp
  refine lt_of_le_of_lt ?_ hc
  exact le_csSup (etaChiSq_set_bddAbove_of_monotoneMean bkmMonotoneMean N A hA hB)
      ⟨X,hX,htr,hne,rfl⟩

private lemma bkm_uniform_unit {d e : ℕ} (N : QuantumChannel d e) {A : Sq d}
    (hA : A.PosDef) (hB : (N.applyMat A).PosDef)
    {c : ℝ} (hc : etaChiSq bkmMean N A hA hB < c) :
    ∀ᶠ B in 𝓝 A, ∀ X ∈ tangents d,
      bkmForm (N.applyMat B, N.applyMat X) < c * bkmForm (B,X) := by
  apply (tangents_compact d).eventually_forall_of_forall_eventually
  rintro X ⟨hs,hX,htr⟩
  have hn : ‖X‖ = 1 := by simpa using hs
  have hne : X ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have hpt := bkm_strict N hA hB hc X hX htr hne
  have h₁ : ContinuousAt (fun z : Sq d × Sq d => bkmForm (N.applyMat z.1,N.applyMat z.2)) (A,X) :=
    (bkmForm_cont (N.applyMat A,N.applyMat X) hB).comp (x := (A,X))
      (f := fun z : Sq d × Sq d => (N.applyMat z.1,N.applyMat z.2))
      (((channel_cont N).comp continuous_fst).prodMk ((channel_cont N).comp continuous_snd)).continuousAt
  have h₂ : ContinuousAt (fun z : Sq d × Sq d => c * bkmForm z) (A,X) :=
    continuousAt_const.mul (bkmForm_cont (A,X) hA)
  exact h₁.tendsto.eventually_lt h₂.tendsto hpt

private lemma bkm_uniform {d e : ℕ} (N : QuantumChannel d e) {A : Sq d}
    (hA : A.PosDef) (hB : (N.applyMat A).PosDef)
    {c : ℝ} (hc : etaChiSq bkmMean N A hA hB < c) :
    ∀ᶠ B in 𝓝 A, B.PosDef → (N.applyMat B).PosDef →
      ∀ X : Sq d, X.IsHermitian → X.trace = 0 → X ≠ 0 →
      bkmForm (N.applyMat B, N.applyMat X) ≤ c * bkmForm (B,X) := by
  filter_upwards [bkm_uniform_unit N hA hB hc] with B h
  intro h₁ h₂ X hX htr hne
  have hx := norm_pos_iff.mpr hne
  let t := ‖X‖⁻¹
  have ht : 0 < t := inv_pos.mpr hx
  have hherm : ((t : ℂ) • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hX.eq, Complex.star_def, Complex.conj_ofReal]
  have hmem : (t : ℂ) • X ∈ tangents d := by
    refine ⟨?_,hherm,?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht, inv_mul_cancel₀ hx.ne']
    · change ((t : ℂ) • X).trace = 0
      rw [Matrix.trace_smul,htr,smul_zero]
  have hpt := h _ hmem
  have hlin : N.applyMat ((t : ℂ) • X) = (t : ℂ) • N.applyMat X := by
    simp [QuantumChannel.applyMat, Finset.smul_sum]
  rw [bkmForm_eq h₂ (applyMat_isHermitian N hherm), bkmForm_eq h₁ hherm,
    hlin, petzPrimalNormSq_real_smul, petzPrimalNormSq_real_smul, mul_left_comm c] at hpt
  rw [bkmForm_eq h₂ (applyMat_isHermitian N hX), bkmForm_eq h₁ hX]
  exact le_of_lt (lt_of_mul_lt_mul_left hpt (sq_nonneg _))

private def localIntegrand {d : ℕ} (A B : Sq d) (t : ℝ) : ℝ :=
  (1-t) * bkmForm (segment A B t,B-A)

private lemma localIntegrand_integrable {d : ℕ} {A B : Sq d} (hA : A.PosDef) (hB : B.PosDef) :
    IntervalIntegrable (localIntegrand A B) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  intro t ht
  have hc := bkmForm_cont (segment A B t,B-A) (line_posDef hB hA ht.1 ht.2)
  have h : ContinuousAt (fun u : ℝ => (segment A B u,B-A)) t := by
    unfold segment
    fun_prop
  exact ((continuousAt_const.sub continuousAt_id).mul
    (hc.comp (x := t) (f := fun u => (segment A B u,B-A)) h)).continuousWithinAt

private lemma local_integral {d : ℕ} (ρ σ : DensityMatrix d)
    (hρ : ρ.mat.PosDef) (hσ : σ.mat.PosDef) :
    (umegakiRelEntropy.D ρ σ).toReal =
      ∫ t in (0 : ℝ)..1, localIntegrand σ.mat ρ.mat t := by
  rw [umegakiD_eq_bkm_integral ρ σ hρ hσ]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [dite_eq_left ht, localIntegrand,
    bkmForm_eq (show (segment σ.mat ρ.mat t).PosDef from line_posDef hρ hσ ht.1 ht.2)
      (hρ.isHermitian.sub hσ.isHermitian)]
  rfl

private lemma segment_eventually {d : ℕ} (A : Sq d) {P : Sq d → Prop}
    (h : ∀ᶠ B in 𝓝 A, P B) :
    ∀ᶠ B in 𝓝 A, ∀ t ∈ Icc (0 : ℝ) 1, P (segment A B t) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  have hc : ContinuousAt (fun z : Sq d × ℝ => segment A z.1 z.2) (A,t) := by
    unfold segment
    fun_prop
  have he : segment A A t = A := by
    unfold segment
    rw [← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]
  exact hc.eventually (by simpa only [he] using h)

private lemma bkm_uniform_ratio_full {d e : ℕ} (N : QuantumChannel d e)
    (σ : DensityMatrix d) (hσ : σ.mat.PosDef) (hN : (N.applyMat σ.mat).PosDef)
    {c : ℝ} (hc : etaChiSq bkmMean N σ.mat hσ hN < c) :
    ∀ᶠ B in 𝓝 σ.mat, ∀ ρ : DensityMatrix d, ρ.mat = B → ρ ≠ σ →
      (umegakiRelEntropy.D (applyDensity N ρ) (applyDensity N σ)).toReal /
        (umegakiRelEntropy.D ρ σ).toReal ≤ c := by
  have hi : ∀ᶠ B in 𝓝 σ.mat, B.det ≠ 0 :=
    continuous_id.matrix_det.continuousAt.eventually_ne (posDef_det_ne_zero hσ)
  have ho : ∀ᶠ B in 𝓝 σ.mat, (N.applyMat B).det ≠ 0 :=
    (channel_cont N).matrix_det.continuousAt.eventually_ne (posDef_det_ne_zero hN)
  filter_upwards [hi, ho, segment_eventually σ.mat (bkm_uniform N hσ hN hc)] with B h₁ h₂ hu
  rintro ρ rfl hne
  have hρ := ρ.posSemidef.posDef_iff_det_ne_zero.mpr h₁
  have hNρ := (applyMat_posSemidef N ρ.posSemidef).posDef_iff_det_ne_zero.mpr h₂
  have hp : 0 < (umegakiRelEntropy.D ρ σ).toReal := by
    apply ENNReal.toReal_pos
    · exact fun h => hne ((umegakiRelEntropy.eq_zero_iff ρ σ).mp h)
    · change umegakiD ρ σ ≠ ⊤
      rw [umegakiD_eq_ofReal_umegakiPosDef ρ σ hρ hσ]
      exact ENNReal.ofReal_ne_top
  rw [div_le_iff₀ hp, local_integral _ _ hNρ hN, local_integral ρ σ hρ hσ,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (localIntegrand_integrable hN hNρ)
    ((localIntegrand_integrable hσ hρ).const_mul c) ?_
  intro u h
  have hseg : segment (N.applyMat σ.mat) (N.applyMat ρ.mat) u =
      N.applyMat (segment σ.mat ρ.mat u) := by
    simp only [segment, QuantumChannel.applyMat, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hsub : N.applyMat ρ.mat - N.applyMat σ.mat = N.applyMat (ρ.mat - σ.mat) := by
    simp only [QuantumChannel.applyMat, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
  change localIntegrand (N.applyMat σ.mat) (N.applyMat ρ.mat) u ≤ c * localIntegrand σ.mat ρ.mat u
  rw [localIntegrand,localIntegrand,hseg,hsub,mul_left_comm c]
  exact mul_le_mul_of_nonneg_left
    (hu u h (line_posDef hρ hσ h.1 h.2) (by rw [← hseg]; exact line_posDef hNρ hN h.1 h.2)
      (ρ.mat - σ.mat) (hρ.isHermitian.sub hσ.isHermitian)
      (by rw [Matrix.trace_sub, ρ.trace_one, σ.trace_one, sub_self])
      (sub_ne_zero.mpr (fun he => hne (densityMatrix_ext he))))
    (sub_nonneg.mpr h.2)

/-- Reinserting the co-restricted output by the support isometry recovers
the entire channel, not just its action on the reference. -/
lemma corestrictChannel_lift {d e : ℕ} (N : QuantumChannel d e) {A : Sq d}
    (hA : A.PosDef) (X : Sq d) :
    let V := posSupportIso (applyMat_posSemidef N hA.posSemidef)
    N.applyMat X = V * (corestrictChannel N hA).applyMat X * Vᴴ := by
  intro V
  change (∑ i, N.kraus i * X * (N.kraus i)ᴴ) =
    V * (∑ i : Fin N.numKraus, Vᴴ * N.kraus i * X * (Vᴴ * N.kraus i)ᴴ) * Vᴴ
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change N.kraus i * X * (N.kraus i)ᴴ =
    V * (Vᴴ * N.kraus i * X * (Vᴴ * N.kraus i)ᴴ) * Vᴴ
  have hv : V * (Vᴴ * N.kraus i) = N.kraus i := by
    rw [← Matrix.mul_assoc]
    exact kraus_lands_in_posSupport N hA i
  calc
    _ = (V * (Vᴴ * N.kraus i)) * X * (V * (Vᴴ * N.kraus i))ᴴ := by rw [hv]
    _ = _ := by rw [Matrix.conjTranspose_mul V]; simp only [Matrix.mul_assoc]

theorem corestrictChannel_umegaki {d e : ℕ} (N : QuantumChannel d e)
    (ρ σ : DensityMatrix d) (hσ : σ.mat.PosDef) :
    umegakiRelEntropy.D (applyDensity N ρ) (applyDensity N σ) =
      umegakiRelEntropy.D (applyDensity (corestrictChannel N hσ) ρ)
        (applyDensity (corestrictChannel N hσ) σ) :=
  umegakiD_isometry_eq _ (posSupportIso_mul_self (applyMat_posSemidef N hσ.posSemidef))
    (applyDensity (corestrictChannel N hσ) ρ) (applyDensity (corestrictChannel N hσ) σ)
    (applyDensity N ρ) (applyDensity N σ) (corestrictChannel_lift N hσ ρ.mat)
    (corestrictChannel_lift N hσ σ.mat)

theorem etaChiSqSupport_bkm_le_etaDAt {d e : ℕ} (N : QuantumChannel d e)
    (σ : DensityMatrix d) (hσ : σ.mat.PosDef) :
    etaChiSqSupport bkmMean N σ.mat hσ ≤ etaDAt umegakiRelEntropy N σ := by
  have he : etaDAt umegakiRelEntropy N σ =
      etaDAt umegakiRelEntropy (corestrictChannel N hσ) σ := by
    unfold etaDAt ratiosAt
    simp_rw [corestrictChannel_umegaki N _ σ hσ]
  rw [he]
  refine Real.sSup_le ?_ ?_
  · rintro _ ⟨X, hX, htr, hne, rfl⟩
    exact bkm_ratio_le_etaDAt_umegaki (corestrictChannel N hσ) σ hσ
      (corestrictChannel_applyMat_posDef N hσ) X hX htr hne
  · apply Real.sSup_nonneg
    rintro _ ⟨ρ, _, _, rfl⟩
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Epsilon-delta form of the punctured limsup bound. The single radius
works simultaneously for all input states, in every direction. -/
def UniformLocalBound {d e : ℕ} (N : QuantumChannel d e) (σ : DensityMatrix d) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : DensityMatrix d, ρ ≠ σ →
    ‖ρ.mat - σ.mat‖ < δ →
    (umegakiRelEntropy.D (applyDensity N ρ) (applyDensity N σ)).toReal /
      (umegakiRelEntropy.D ρ σ).toReal ≤ c + ε

theorem bkm_uniform_local_on_support {d e : ℕ} (N : QuantumChannel d e)
    (σ : DensityMatrix d) (hσ : σ.mat.PosDef) :
    UniformLocalBound N σ (etaChiSqSupport bkmMean N σ.mat hσ) := by
  intro ε hε
  have h := bkm_uniform_ratio_full (corestrictChannel N hσ) σ hσ
    (corestrictChannel_applyMat_posDef N hσ) (lt_add_of_pos_right _ hε)
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,hδ,fun ρ hne hdist => ?_⟩
  rw [corestrictChannel_umegaki N ρ σ hσ]
  exact hb (by rwa [dist_eq_norm] : dist ρ.mat σ.mat < δ) ρ rfl hne

/-- Corollary 1, including rank-deficient outputs and all four flatness
alternatives. The local upper bound, tensorization identity and comparison
to the fixed-reference entropy coefficients are stated separately. -/
theorem corollary1_bkm_uniform_no_violation {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ e₁) (N₂ : QuantumChannel d₂ e₂)
    (σ₁ : DensityMatrix d₁) (σ₂ : DensityMatrix d₂)
    (h₁ : σ₁.mat.PosDef) (h₂ : σ₂.mat.PosDef)
    (hflat : σ₁.mat = maxMixedMat d₁ ∨ σ₂.mat = maxMixedMat d₂ ∨
      IsFlatOnSupport (applyMat_posSemidef N₁ h₁.posSemidef) ∨
      IsFlatOnSupport (applyMat_posSemidef N₂ h₂.posSemidef)) :
    let N := channelTensor N₁ N₂
    let σ := kronDensity σ₁ σ₂
    let η := etaChiSqSupport bkmMean N σ.mat (kronMat_posDef h₁ h₂)
    let C := max (etaChiSqSupport bkmMean N₁ σ₁.mat h₁) (etaChiSqSupport bkmMean N₂ σ₂.mat h₂)
    UniformLocalBound N σ η ∧ η = C ∧
      C ≤ max (etaDAt umegakiRelEntropy N₁ σ₁) (etaDAt umegakiRelEntropy N₂ σ₂) := by
  intro N σ η C
  have hd {a : ℕ} (τ : DensityMatrix a) : 1 ≤ a := by
    by_contra! hz
    have he : a = 0 := by omega
    subst a
    have ht := τ.trace_one
    simp [Matrix.trace] at ht
  have hd₁ := hd σ₁
  have hd₂ := hd σ₂
  refine ⟨bkm_uniform_local_on_support N σ _, le_antisymm ?_ ?_,
    max_le_max (etaChiSqSupport_bkm_le_etaDAt N₁ σ₁ h₁)
      (etaChiSqSupport_bkm_le_etaDAt N₂ σ₂ h₂)⟩
  · by_contra! hv
    obtain ⟨a,b,c,d⟩ := corollary1_nonflat_on_support bkmMonotoneMean hd₁ hd₂ N₁ N₂
      σ₁.mat σ₂.mat h₁ h₂ σ₁.trace_one σ₂.trace_one hv
    exact hflat.elim a (fun h => h.elim b (fun g => g.elim c d))
  · change C ≤ etaChiSqSupport bkmMean (channelTensor N₁ N₂)
      (kronMat σ₁.mat σ₂.mat) (kronMat_posDef h₁ h₂)
    rw [etaChiSqSupport_channelTensor_eq]
    exact tensor_etaChiSq_lower bkmMonotoneMean hd₁ hd₂ (corestrictChannel N₁ h₁)
      (corestrictChannel N₂ h₂) σ₁.mat σ₂.mat h₁ h₂ σ₁.trace_one σ₂.trace_one
      (corestrictChannel_applyMat_posDef N₁ h₁) (corestrictChannel_applyMat_posDef N₂ h₂)

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
