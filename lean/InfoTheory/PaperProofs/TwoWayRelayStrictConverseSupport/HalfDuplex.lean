import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Concat
import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Master

/-! The two-phase half-duplex channel: an uplink phase in which both terminals transmit, followed by
a downlink phase in which the relay transmits. Many copies of a two-phase code are overlapped to form
a full-duplex code, so that the strict converse for the full-duplex channel applies. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

/-! ### Converse for one Gaussian link -/

section Link

variable {M : Type*} [Fintype M] [Nonempty M] [MeasurableSpace M] [DiscreteMeasurableSpace M]
variable {𝒲 : Type*} [MeasurableSpace 𝒲] {n : ℕ}

lemma integral_dot_noise (pm : Measure (M × 𝒲)) [IsProbabilityMeasure pm] {X : M × 𝒲 → V n}
    (hX : Measurable X) (hi : Integrable (fun p => nsq (X p)) pm) :
    ∫ ω : (M × 𝒲) × V n, dot (X ω.1) ω.2 ∂(pm.prod (gam n 1)) = 0 := by
  have i1 : Integrable (fun ω : (M × 𝒲) × V n => nsq (X ω.1)) (pm.prod (gam n 1)) :=
    hi.comp_fst (gam n 1)
  have i2 : Integrable (fun ω : (M × 𝒲) × V n => nsq ω.2) (pm.prod (gam n 1)) :=
    (integrable_nsq_gam (n := n) (v := 1)).comp_snd pm
  have mX : Measurable fun ω : (M × 𝒲) × V n => X ω.1 := hX.comp measurable_fst
  have hle : ∀ (x : V n) (i : Fin n), x i ^ 2 ≤ nsq x := fun x i =>
    Finset.single_le_sum (f := fun i => x i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have i3 : ∀ i ∈ Finset.univ, Integrable (fun ω : (M × 𝒲) × V n => X ω.1 i * ω.2 i)
      (pm.prod (gam n 1)) := fun i _ => by
    have m1 : Measurable fun ω : (M × 𝒲) × V n => X ω.1 i * ω.2 i := by
      exact ((measurable_pi_apply i).comp mX).fun_mul ((measurable_pi_apply i).comp measurable_snd)
    refine (i1.add i2).mono' m1.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have h1 := hle (X ω.1) i
    have h2 := hle ω.2 i
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (X ω.1 i + ω.2 i), nsq_nonneg (X ω.1), nsq_nonneg ω.2]
    · nlinarith [sq_nonneg (X ω.1 i - ω.2 i), nsq_nonneg (X ω.1), nsq_nonneg ω.2]
  unfold dot
  rw [integral_finsetSum _ i3]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := integral_prod_mul (μ := pm) (ν := gam n 1) (fun p => X p i) (fun z : V n => z i)
  have h0 : ∫ z : V n, z i ∂(gam n 1) = 0 := by
    have e := (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 (1 : ℝ).toNNReal) i)
    have e2 : ∫ z : V n, z i ∂(gam n 1) = ∫ x, x ∂(gaussianReal 0 (1 : ℝ).toNNReal) := by
      have k := integral_map (μ := gam n 1) (f := fun x : ℝ => x)
        (measurable_pi_apply (X := fun _ : Fin n => ℝ) i).aemeasurable aestronglyMeasurable_id
      have k2 : (gam n 1).map (fun z : V n => z i) = gaussianReal 0 (1 : ℝ).toNNReal := e.map_eq
      rw [k2] at k
      exact k.symm
    rw [e2, integral_id_gaussianReal]
  rw [h, h0, mul_zero]

/-- **One Gaussian link with side information at the receiver.** A uniform message, independent of
the side information, that is decoded with error probability at most `ε` from `n` uses of a Gaussian
link of power `P` satisfies `(1-ε) ln |M| ≤ ln 2 + n C(P)`. -/
theorem link_cut (ν : Measure 𝒲) [IsProbabilityMeasure ν] {P : ℝ} (hP : 0 ≤ P)
    {X : M × 𝒲 → V n} (hX : Measurable X)
    (hE : ∫⁻ ω : (M × 𝒲) × V n, ENNReal.ofReal (nsq (X ω.1))
      ∂(((unif M).prod ν).prod (gam n 1)) ≤ ENNReal.ofReal (n * P))
    {g : 𝒲 × V n → M} (hg : Measurable g) {ε : ℝ} (hε : 0 ≤ ε)
    (he : (((unif M).prod ν).prod (gam n 1)) {ω | g (ω.1.2, X ω.1 + ω.2) ≠ ω.1.1} ≤
      ENNReal.ofReal ε) :
    (1 - ε) * Real.log (Fintype.card M) ≤ Real.log 2 + n * Cap P := by
  set pm : Measure (M × 𝒲) := (unif M).prod ν with hpm
  set μ := pm.prod (gam n 1) with hμ
  have hU : Measurable fun ω : (M × 𝒲) × V n => ω.1.1 := by fun_prop
  have mX : Measurable fun ω : (M × 𝒲) × V n => X ω.1 := hX.comp measurable_fst
  have mZ : Measurable fun ω : (M × 𝒲) × V n => ω.2 := measurable_snd
  have mY : Measurable fun ω : (M × 𝒲) × V n => X ω.1 + ω.2 := mX.fun_add mZ
  have hO : Measurable fun ω : (M × 𝒲) × V n => (ω.1.2, X ω.1 + ω.2) :=
    (measurable_snd.comp measurable_fst).prodMk mY
  have hF := fano (μ := μ) hU hO hg hε he
  have hR := isPost_post (μ := μ) hU hO
  set R := post μ (fun ω : (M × 𝒲) × V n => ω.1.1) (fun ω => (ω.1.2, X ω.1 + ω.2)) with hRd
  have hN : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have hv : 0 < 1 + P := by linarith
  -- energies
  have iX : Integrable (fun ω : (M × 𝒲) × V n => nsq (X ω.1)) μ := by
    refine ⟨(measurable_nsq.comp mX).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => nsq_nonneg _)]
    exact hE.trans_lt ENNReal.ofReal_lt_top
  have eX : ∫ ω, nsq (X ω.1) ∂μ ≤ n * P := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => nsq_nonneg _)
      (measurable_nsq.comp mX).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hE
  have iXp : Integrable (fun p => nsq (X p)) pm := by
    refine ⟨(measurable_nsq.comp hX).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => nsq_nonneg _)]
    have e := (measurePreserving_fst (μ := pm) (ν := gam n 1)).lintegral_comp
      (f := fun p => ENNReal.ofReal (nsq (X p))) (measurable_nsq.comp hX).ennreal_ofReal
    rw [← e]
    exact hE.trans_lt ENNReal.ofReal_lt_top
  have iZ : Integrable (fun ω : (M × 𝒲) × V n => nsq ω.2) μ :=
    (integrable_nsq_gam (n := n) (v := 1)).comp_snd pm
  have eZ : ∫ ω : (M × 𝒲) × V n, nsq ω.2 ∂μ = n := by
    have h1 := integral_fun_snd (μ := pm) (ν := gam n 1) (fun z : V n => nsq z)
    rw [integral_nsq_gam zero_le_one] at h1
    simpa using h1
  have iY : Integrable (fun ω : (M × 𝒲) × V n => nsq (X ω.1 + ω.2)) μ :=
    Sys.integrable_nsq_add mX mZ iX iZ
  have eY : ∫ ω : (M × 𝒲) × V n, nsq (X ω.1 + ω.2) ∂μ ≤ n * (1 + P) := by
    rw [Sys.integral_nsq_add mX mZ iX iZ, integral_dot_noise pm hX iXp, eZ]
    linarith
  -- the test function
  let T : M → 𝒲 × V n → ℝ := fun m o => R m o * Fintype.card M * gd (1 + P) o.2
  have hTm : ∀ m, Measurable (T m) := fun m =>
    ((hR.meas m).mul_const _).fun_mul ((measurable_gd _).comp measurable_snd)
  have hT0 : ∀ m o, 0 ≤ T m o := fun m o =>
    mul_nonneg (mul_nonneg (hR.nonneg _ _) hN.le) (gd_nonneg hv _)
  have mTe : Measurable fun ω : (M × 𝒲) × V n => T ω.1.1 (ω.1.2, X ω.1 + ω.2) :=
    measurable_eval_finite hTm hU hO
  have mD : Measurable fun ω : (M × 𝒲) × V n => T ω.1.1 (ω.1.2, X ω.1 + ω.2) / gd 1 ω.2 :=
    mTe.fun_div ((measurable_gd 1).comp mZ)
  have hInt : ∫⁻ ω : (M × 𝒲) × V n,
      ENNReal.ofReal (T ω.1.1 (ω.1.2, X ω.1 + ω.2) / gd 1 ω.2) ∂μ ≤ 1 := by
    have s1 : ∀ p : M × 𝒲, ∫⁻ z : V n, ENNReal.ofReal (T p.1 (p.2, X p + z) / gd 1 z) ∂(gam n 1) =
        ∫⁻ x : V n, ENNReal.ofReal (T p.1 (p.2, x)) := fun p => by
      have m1 : Measurable fun x : V n => ENNReal.ofReal (T p.1 (p.2, x) / gd 1 (x - X p)) := by
        have a1 : Measurable fun x : V n => T p.1 (p.2, x) := (hTm p.1).comp measurable_prodMk_left
        have a2 : Measurable fun x : V n => gd 1 (x - X p) :=
          (measurable_gd 1).comp (measurable_id.sub_const _)
        exact (a1.fun_div a2).ennreal_ofReal
      have h1 := lintegral_gam_shift one_pos m1 (X p)
      simp only [add_sub_cancel_left] at h1
      rw [h1]
      refine lintegral_congr fun x => ?_
      have hg1 := gd_pos one_pos (x - X p)
      rw [← ENNReal.ofReal_mul (div_nonneg (hT0 _ _) hg1.le), div_mul_cancel₀ _ hg1.ne']
    rw [hμ, lintegral_prod _ mD.ennreal_ofReal.aemeasurable]
    simp only [s1]
    have m2 : ∀ m, Measurable fun p : 𝒲 × V n => ENNReal.ofReal (T m p) := fun m =>
      (hTm m).ennreal_ofReal
    have m3 : Measurable fun p : M × 𝒲 => ∫⁻ x : V n, ENNReal.ofReal (T p.1 (p.2, x)) :=
      measurable_from_prod_countable_right fun m => (m2 m).lintegral_prod_right'
    rw [hpm, lintegral_prod _ m3.aemeasurable, lintegral_unif]
    have hcard : (Fintype.card M : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Fintype.card M) = 1 := by
      rw [ENNReal.ofReal_natCast]
      exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)
    have mr : ∀ m, Measurable fun p : 𝒲 × V n => ENNReal.ofReal (R m p) *
        ENNReal.ofReal (gd (1 + P) p.2) := fun m =>
      (hR.meas m).ennreal_ofReal.fun_mul ((measurable_gd _).comp measurable_snd).ennreal_ofReal
    have s2 : ∀ m, (Fintype.card M : ℝ≥0∞)⁻¹ * ∫⁻ w, (∫⁻ x : V n, ENNReal.ofReal (T m (w, x))) ∂ν =
        ∫⁻ w, (∫⁻ x : V n, ENNReal.ofReal (R m (w, x)) * ENNReal.ofReal (gd (1 + P) x)) ∂ν := by
      intro m
      have m4 : Measurable fun w => ∫⁻ x : V n, ENNReal.ofReal (T m (w, x)) :=
        (m2 m).lintegral_prod_right'
      rw [← lintegral_const_mul _ m4]
      refine lintegral_congr fun w => ?_
      have m5 : Measurable fun x : V n => ENNReal.ofReal (T m (w, x)) :=
        (m2 m).comp measurable_prodMk_left
      rw [← lintegral_const_mul _ m5]
      refine lintegral_congr fun x => ?_
      change _ * ENNReal.ofReal (R m (w, x) * Fintype.card M * gd (1 + P) x) = _
      rw [ENNReal.ofReal_mul (mul_nonneg (hR.nonneg _ _) hN.le), ENNReal.ofReal_mul (hR.nonneg _ _)]
      calc _ = ((Fintype.card M : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Fintype.card M)) *
            (ENNReal.ofReal (R m (w, x)) * ENNReal.ofReal (gd (1 + P) x)) := by ring
        _ = _ := by rw [hcard, one_mul]
    simp only [s2]
    rw [← lintegral_finsetSum _ fun m _ => (mr m).lintegral_prod_right']
    have s3 : ∀ w, ∑ m, ∫⁻ x : V n, ENNReal.ofReal (R m (w, x)) * ENNReal.ofReal (gd (1 + P) x) =
        1 := fun w => by
      have mw : ∀ m ∈ Finset.univ, Measurable fun x : V n =>
          ENNReal.ofReal (R m (w, x)) * ENNReal.ofReal (gd (1 + P) x) := fun m _ =>
        (mr m).comp measurable_prodMk_left
      rw [← lintegral_finsetSum _ mw]
      have : ∀ x : V n, ∑ m, ENNReal.ofReal (R m (w, x)) * ENNReal.ofReal (gd (1 + P) x) =
          ENNReal.ofReal (gd (1 + P) (x - 0)) := fun x => by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun m _ => hR.nonneg m _, hR.sum_one,
          ENNReal.ofReal_one, one_mul, sub_zero]
      simp only [this]
      exact lintegral_gd_shift hv 0
    simp only [s3]
    simp
  have hpos := hR.pos_ae hU hO
  have key := integral_log_nonpos (μ := μ) mD.aestronglyMeasurable
    (by filter_upwards [hpos] with ω h using
      div_pos (mul_pos (mul_pos h hN) (gd_pos hv _)) (gd_pos one_pos _)) hInt
  have i5 := hR.integrable_log hU hO
  have e6 : ∫ ω, Real.log (T ω.1.1 (ω.1.2, X ω.1 + ω.2) / gd 1 ω.2) ∂μ =
      ∫ ω, (Real.log (R ω.1.1 (ω.1.2, X ω.1 + ω.2)) + (Real.log (Fintype.card M) - lz n (1 + P) +
        lz n 1) + (nsq ω.2 / 2 - nsq (X ω.1 + ω.2) / (2 * (1 + P)))) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hpos] with ω h
    change Real.log (R ω.1.1 (ω.1.2, X ω.1 + ω.2) * Fintype.card M * gd (1 + P) (X ω.1 + ω.2) /
      gd 1 ω.2) = _
    rw [Real.log_div (mul_pos (mul_pos h hN) (gd_pos hv _)).ne' (gd_pos one_pos _).ne',
      Real.log_mul (mul_pos h hN).ne' (gd_pos hv _).ne', Real.log_mul h.ne' hN.ne', log_gd hv,
      log_gd one_pos]
    ring
  have ic : Integrable (fun _ : (M × 𝒲) × V n => Real.log (Fintype.card M) - lz n (1 + P) +
      lz n 1) μ := integrable_const _
  have i7 : Integrable (fun ω : (M × 𝒲) × V n => nsq ω.2 / 2) μ := iZ.div_const _
  have i8 : Integrable (fun ω : (M × 𝒲) × V n => nsq (X ω.1 + ω.2) / (2 * (1 + P))) μ :=
    iY.div_const _
  rw [e6, integral_add (i5.fun_add ic) (i7.fun_sub i8), integral_add i5 ic, integral_sub i7 i8,
    integral_div, integral_div, eZ] at key
  simp only [integral_const, probReal_univ, one_smul] at key
  have h9 : (∫ ω : (M × 𝒲) × V n, nsq (X ω.1 + ω.2) ∂μ) / (2 * (1 + P)) ≤ n / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h10 := lz_sub n hv
  have hc : condEnt μ (fun ω : (M × 𝒲) × V n => ω.1.1) (fun ω => (ω.1.2, X ω.1 + ω.2)) =
    -∫ ω, Real.log (R ω.1.1 (ω.1.2, X ω.1 + ω.2)) ∂μ := rfl
  rw [hc] at hF
  unfold Cap
  linarith

end Link

/-! ### Two-phase codes -/

/-- A two-phase code. In the uplink phase of length `n₁` both terminals transmit, and in the downlink
phase of length `n₂` the relay transmits a function of all it has received. A terminal hears nothing
while it transmits, so its input depends on its message only. -/
structure TwoPhase (n₁ n₂ NA NB : ℕ) where
  fA : Fin NA → V n₁
  fB : Fin NB → V n₁
  fR : V n₁ → V n₂
  dA : Fin NA → V n₂ → Fin NB
  dB : Fin NB → V n₂ → Fin NA
  mfR : Measurable fR
  mdA : ∀ a, Measurable (dA a)
  mdB : ∀ b, Measurable (dB b)

/-- Messages and the noises at the relay, at terminal `A` and at terminal `B`. -/
abbrev TPO (n₁ n₂ NA NB : ℕ) := (Fin NA × Fin NB) × (V n₁ × (V n₂ × V n₂))

namespace TwoPhase

variable {n₁ n₂ NA NB : ℕ} (c : TwoPhase n₁ n₂ NA NB)

/-- Law of the messages and noises. -/
noncomputable def law (n₁ n₂ NA NB : ℕ) : Measure (TPO n₁ n₂ NA NB) :=
  (unif (Fin NA × Fin NB)).prod ((gam n₁ 1).prod ((gam n₂ 1).prod (gam n₂ 1)))

/-- Output of the relay. -/
def yR (ω : TPO n₁ n₂ NA NB) : V n₁ := c.fA ω.1.1 + c.fB ω.1.2 + ω.2.1
/-- Output of terminal `A`. -/
def yA (ω : TPO n₁ n₂ NA NB) : V n₂ := c.fR (c.yR ω) + ω.2.2.1
/-- Output of terminal `B`. -/
def yB (ω : TPO n₁ n₂ NA NB) : V n₂ := c.fR (c.yR ω) + ω.2.2.2

/-- The event that at least one terminal decodes incorrectly. -/
def errSet : Set (TPO n₁ n₂ NA NB) :=
  {ω | c.dA ω.1.1 (c.yA ω) ≠ ω.1.2 ∨ c.dB ω.1.2 (c.yB ω) ≠ ω.1.1}

/-- Error probability. -/
noncomputable def perr : ℝ≥0∞ := law n₁ n₂ NA NB c.errSet

/-- Expected average power at most `s` for each node over the phase in which it transmits. -/
structure PowerLE (s : ℝ) : Prop where
  A : ∫⁻ ω, ENNReal.ofReal (nsq (c.fA ω.1.1)) ∂(law n₁ n₂ NA NB) ≤ ENNReal.ofReal (n₁ * s)
  B : ∫⁻ ω, ENNReal.ofReal (nsq (c.fB ω.1.2)) ∂(law n₁ n₂ NA NB) ≤ ENNReal.ofReal (n₁ * s)
  R : ∫⁻ ω, ENNReal.ofReal (nsq (c.fR (c.yR ω))) ∂(law n₁ n₂ NA NB) ≤ ENNReal.ofReal (n₂ * s)

lemma measurable_xA : Measurable fun ω : TPO n₁ n₂ NA NB => c.fA ω.1.1 :=
  (measurable_of_countable c.fA).comp (measurable_fst.comp measurable_fst)
lemma measurable_xB : Measurable fun ω : TPO n₁ n₂ NA NB => c.fB ω.1.2 :=
  (measurable_of_countable c.fB).comp (measurable_snd.comp measurable_fst)
lemma measurable_yR : Measurable c.yR :=
  (c.measurable_xA.fun_add c.measurable_xB).fun_add (measurable_fst.comp measurable_snd)
lemma measurable_xR : Measurable fun ω => c.fR (c.yR ω) := c.mfR.comp c.measurable_yR
lemma measurable_yA : Measurable c.yA :=
  c.measurable_xR.fun_add (measurable_fst.comp (measurable_snd.comp measurable_snd))
lemma measurable_yB : Measurable c.yB :=
  c.measurable_xR.fun_add (measurable_snd.comp (measurable_snd.comp measurable_snd))

lemma measurable_dA' : Measurable fun p : Fin NA × V n₂ => c.dA p.1 p.2 :=
  measurable_from_prod_countable_right fun a => c.mdA a
lemma measurable_dB' : Measurable fun p : Fin NB × V n₂ => c.dB p.1 p.2 :=
  measurable_from_prod_countable_right fun b => c.mdB b

lemma measurableSet_errSet : MeasurableSet c.errSet := by
  have a1 : Measurable fun ω : TPO n₁ n₂ NA NB => ω.1.1 := measurable_fst.comp measurable_fst
  have b1 : Measurable fun ω : TPO n₁ n₂ NA NB => ω.1.2 := measurable_snd.comp measurable_fst
  exact (measurableSet_eq_fun (c.measurable_dA'.comp (a1.prodMk c.measurable_yA)) b1).compl.union
    (measurableSet_eq_fun (c.measurable_dB'.comp (b1.prodMk c.measurable_yB)) a1).compl

end TwoPhase

/-! ### Bounds on each phase -/

lemma unif_prod (α β : Type*) [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] :
    unif (α × β) = (unif α).prod (unif β) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_prod _ hf.aemeasurable, lintegral_unif, lintegral_unif, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lintegral_unif, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp))
    (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc]

section Rearr

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ] (a : Measure α) (b : Measure β) (g : Measure γ) (d : Measure δ)
  [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure g] [IsProbabilityMeasure d]

/-- Rearrangement for the uplink. -/
lemma mp_up : MeasurePreserving (fun ω : (α × β) × (γ × (δ × δ)) => ((ω.1.1, (ω.1.2, ω.2.2.2)), ω.2.1))
    ((a.prod b).prod (g.prod (d.prod d))) ((a.prod (b.prod d)).prod g) := by
  have s1 : MeasurePreserving (fun x : γ × (δ × δ) => (x.2.2, x.1)) (g.prod (d.prod d)) (d.prod g) :=
    Measure.measurePreserving_swap.comp ((MeasurePreserving.id g).prod measurePreserving_snd)
  have s2 := (measurePreserving_prodAssoc (a.prod b) d g).symm MeasurableEquiv.prodAssoc
  have s3 := (measurePreserving_prodAssoc a b d).prod (MeasurePreserving.id g)
  exact s3.comp (s2.comp ((MeasurePreserving.id (a.prod b)).prod s1))

/-- Rearrangement for the downlink. -/
lemma mp_down : MeasurePreserving
    (fun ω : (α × β) × (γ × (δ × δ)) => ((ω.1.2, (ω.1.1, ω.2.1)), ω.2.2.1))
    ((a.prod b).prod (g.prod (d.prod d))) ((b.prod (a.prod g)).prod d) := by
  have s1 : MeasurePreserving (fun x : γ × (δ × δ) => (x.1, x.2.1)) (g.prod (d.prod d)) (g.prod d) :=
    (MeasurePreserving.id g).prod measurePreserving_fst
  have s0 : MeasurePreserving (Prod.swap : α × β → β × α) (a.prod b) (b.prod a) :=
    Measure.measurePreserving_swap
  have s2 := (measurePreserving_prodAssoc (b.prod a) g d).symm MeasurableEquiv.prodAssoc
  have s3 := (measurePreserving_prodAssoc b a g).prod (MeasurePreserving.id d)
  exact s3.comp (s2.comp (s0.prod s1))

end Rearr

namespace TwoPhase

variable {n₁ n₂ NA NB : ℕ} (c : TwoPhase n₁ n₂ NA NB)

/-- The uplink phase bounds the rate. -/
theorem uplink_le [NeZero NA] [NeZero NB] {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (hp : c.PowerLE s)
    (he : c.perr ≤ ENNReal.ofReal ε) :
    (1 - ε) * Real.log NA ≤ Real.log 2 + n₁ * Cap s := by
  have T := mp_up (unif (Fin NA)) (unif (Fin NB)) (gam n₁ 1) (gam n₂ 1)
  rw [← unif_prod] at T
  let X : Fin NA × (Fin NB × V n₂) → V n₁ := fun p => c.fA p.1
  let g : (Fin NB × V n₂) × V n₁ → Fin NA := fun p =>
    c.dB p.1.1 (c.fR (p.2 + c.fB p.1.1) + p.1.2)
  have hX : Measurable X := (measurable_of_countable c.fA).comp measurable_fst
  have hg : Measurable g := by
    have m0 : Measurable fun p : (Fin NB × V n₂) × V n₁ => p.1.1 := measurable_fst.comp measurable_fst
    have m1 : Measurable fun p : (Fin NB × V n₂) × V n₁ => p.2 + c.fB p.1.1 :=
      measurable_snd.fun_add ((measurable_of_countable c.fB).comp m0)
    have m2 : Measurable fun p : (Fin NB × V n₂) × V n₁ => c.fR (p.2 + c.fB p.1.1) + p.1.2 :=
      (c.mfR.comp m1).fun_add (measurable_snd.comp measurable_fst)
    exact c.measurable_dB'.comp (m0.prodMk m2)
  have h := link_cut (M := Fin NA) ((unif (Fin NB)).prod (gam n₂ 1)) hs hX (by
      have mE : Measurable fun ω : (Fin NA × (Fin NB × V n₂)) × V n₁ => ENNReal.ofReal (nsq (X ω.1)) :=
        (measurable_nsq.comp (hX.comp measurable_fst)).ennreal_ofReal
      have eE := T.lintegral_comp mE
      rw [← eE]
      exact hp.A) hg hε (by
      have mS : MeasurableSet {ω : (Fin NA × (Fin NB × V n₂)) × V n₁ |
          g (ω.1.2, X ω.1 + ω.2) ≠ ω.1.1} := by
        have m3 : Measurable fun ω : (Fin NA × (Fin NB × V n₂)) × V n₁ => (ω.1.2, X ω.1 + ω.2) :=
          (measurable_snd.comp measurable_fst).prodMk ((hX.comp measurable_fst).fun_add measurable_snd)
        exact (measurableSet_eq_fun (hg.comp m3) (measurable_fst.comp measurable_fst)).compl
      rw [← T.measure_preimage mS.nullMeasurableSet]
      refine (measure_mono fun ω hω => Or.inr ?_).trans he
      have e : c.yR ω = c.fA ω.1.1 + ω.2.1 + c.fB ω.1.2 := by unfold yR; abel
      have e2 : c.yB ω = c.fR (c.fA ω.1.1 + ω.2.1 + c.fB ω.1.2) + ω.2.2.2 := by unfold yB; rw [e]
      rw [e2]; exact hω)
  rwa [Fintype.card_fin] at h

/-- The downlink phase bounds the rate. -/
theorem downlink_le [NeZero NA] [NeZero NB] {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (hp : c.PowerLE s)
    (he : c.perr ≤ ENNReal.ofReal ε) :
    (1 - ε) * Real.log NB ≤ Real.log 2 + n₂ * Cap s := by
  have T := mp_down (unif (Fin NA)) (unif (Fin NB)) (gam n₁ 1) (gam n₂ 1)
  rw [← unif_prod] at T
  let X : Fin NB × (Fin NA × V n₁) → V n₂ := fun p => c.fR (c.fA p.2.1 + c.fB p.1 + p.2.2)
  let g : (Fin NA × V n₁) × V n₂ → Fin NB := fun p => c.dA p.1.1 p.2
  have hX : Measurable X := by
    have m1 : Measurable fun p : Fin NB × (Fin NA × V n₁) => c.fA p.2.1 :=
      (measurable_of_countable c.fA).comp (measurable_fst.comp measurable_snd)
    have m2 : Measurable fun p : Fin NB × (Fin NA × V n₁) => c.fB p.1 :=
      (measurable_of_countable c.fB).comp measurable_fst
    exact c.mfR.comp ((m1.fun_add m2).fun_add (measurable_snd.comp measurable_snd))
  have hg : Measurable g :=
    c.measurable_dA'.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h := link_cut (M := Fin NB) ((unif (Fin NA)).prod (gam n₁ 1)) hs hX (by
      have mE : Measurable fun ω : (Fin NB × (Fin NA × V n₁)) × V n₂ => ENNReal.ofReal (nsq (X ω.1)) :=
        (measurable_nsq.comp (hX.comp measurable_fst)).ennreal_ofReal
      have eE := T.lintegral_comp mE
      rw [← eE]
      exact hp.R) hg hε (by
      have mS : MeasurableSet {ω : (Fin NB × (Fin NA × V n₁)) × V n₂ |
          g (ω.1.2, X ω.1 + ω.2) ≠ ω.1.1} := by
        have m3 : Measurable fun ω : (Fin NB × (Fin NA × V n₁)) × V n₂ => (ω.1.2, X ω.1 + ω.2) :=
          (measurable_snd.comp measurable_fst).prodMk ((hX.comp measurable_fst).fun_add measurable_snd)
        exact (measurableSet_eq_fun (hg.comp m3) (measurable_fst.comp measurable_fst)).compl
      rw [← T.measure_preimage mS.nullMeasurableSet]
      exact (measure_mono fun ω hω => Or.inl hω).trans he)
  rwa [Fintype.card_fin] at h

/-! ### Overlapping many copies -/

section Pipe

variable {m : ℕ} (K : ℕ) (h₁ : n₁ ≤ m) (h₂ : n₂ ≤ m)

/-- Time of the `j`-th uplink symbol of copy `k`: it is sent in slot `k`. -/
def up (k : Fin K) (j : Fin n₁) : Fin ((K + 1) * m) := finProdFinEquiv (k.castSucc, Fin.castLE h₁ j)
/-- Time of the `j`-th downlink symbol of copy `k`: it is sent in slot `k + 1`. -/
def dn (k : Fin K) (j : Fin n₂) : Fin ((K + 1) * m) := finProdFinEquiv (k.succ, Fin.castLE h₂ j)

lemma up_injective (k : Fin K) : Function.Injective (up K h₁ k) := fun i j h => by
  have := congrArg Prod.snd (finProdFinEquiv.injective h)
  exact Fin.castLE_injective h₁ this

lemma dn_injective (k : Fin K) : Function.Injective (dn K h₂ k) := fun i j h => by
  have := congrArg Prod.snd (finProdFinEquiv.injective h)
  exact Fin.castLE_injective h₂ this

lemma up_lt_dn (k : Fin K) (j : Fin n₁) (j' : Fin n₂) : up K h₁ k j < dn K h₂ k j' := by
  rw [Fin.lt_def]
  have h := j.2
  change (j : ℕ) + m * (k : ℕ) < (j' : ℕ) + m * ((k : ℕ) + 1)
  rw [Nat.mul_add, Nat.mul_one]; omega

/-- Message of copy `k`. -/
def part {N : ℕ} (a : Fin (N ^ K)) (k : Fin K) : Fin N := finFunctionFinEquiv.symm a k

/-- Extension of a past by zeros. -/
def ext {n : ℕ} (i : Fin n) (p : Fin i → ℝ) : V n := fun t => if h : t < i then p ⟨t, h⟩ else 0

lemma ext_past {n : ℕ} {i t : Fin n} (h : t < i) (y : V n) : ext i (past i y) t = y t := by
  unfold ext past; rw [dif_pos h]

lemma measurable_ext {n : ℕ} (i : Fin n) : Measurable (ext i) := by
  refine measurable_pi_iff.mpr fun t => ?_
  by_cases h : t < i
  · simp only [ext, dif_pos h]; exact measurable_pi_apply _
  · simp only [ext, dif_neg h]; exact measurable_const

/-- A block of length `ℓ ≤ m` padded by zeros to length `m`. -/
def pad {ℓ : ℕ} (x : V ℓ) (j : Fin m) : ℝ := if h : (j : ℕ) < ℓ then x ⟨j, h⟩ else 0

lemma pad_castLE {ℓ : ℕ} (h : ℓ ≤ m) (x : V ℓ) (j : Fin ℓ) : pad x (Fin.castLE h j) = x j := by
  unfold pad; rw [dif_pos (show ((Fin.castLE h j : Fin m) : ℕ) < ℓ from j.2)]; rfl

lemma sum_pad {ℓ : ℕ} (h : ℓ ≤ m) (x : V ℓ) : ∑ j : Fin m, pad x j ^ 2 = nsq x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  have e1 : ∀ j : Fin ℓ, pad x (Fin.castAdd d j) = x j := fun j => pad_castLE h x j
  have e2 : ∀ j : Fin d, pad x (Fin.natAdd ℓ j) = 0 := fun j => by
    unfold pad; rw [dif_neg (by simp)]
  simp only [e1, e2]
  simp [nsq]

lemma measurable_pad {ℓ : ℕ} (j : Fin m) : Measurable fun x : V ℓ => pad x j := by
  unfold pad
  by_cases h : (j : ℕ) < ℓ
  · simp only [dif_pos h]; exact measurable_pi_apply _
  · simp only [dif_neg h]; exact measurable_const

/-- Terminal input at slot `q.1`, position `q.2`: copy `q.1`, and silence in the last slot. -/
def tin {N : ℕ} (f : Fin N → V n₁) (a : Fin (N ^ K)) (q : Fin (K + 1) × Fin m) : ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) 0 (fun k => pad (f (part K a k)) q.2) q.1

/-- Relay input at slot `q.1`, position `q.2`: silence in slot `0`, then copy `q.1 - 1`. -/
def rin (y : V ((K + 1) * m)) (q : Fin (K + 1) × Fin m) : ℝ :=
  Fin.cases (motive := fun _ => ℝ) 0 (fun k => pad (c.fR fun j => y (up K h₁ k j)) q.2) q.1

lemma measurable_rin (q : Fin (K + 1) × Fin m) : Measurable fun y => c.rin K h₁ y q := by
  obtain ⟨k, j⟩ := q
  refine Fin.cases ?_ (fun k => ?_) k
  · exact measurable_const
  · have m1 : Measurable fun y : V ((K + 1) * m) => fun j => y (up K h₁ k j) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply _
    exact (measurable_pad j).comp (c.mfR.comp m1)

/-- `K` overlapped copies of a two-phase code form a full-duplex code of length `(K+1) m`. -/
def pipe : Code ((K + 1) * m) (NA ^ K) (NB ^ K) where
  fA i a _ := tin K c.fA a (finProdFinEquiv.symm i)
  fB i b _ := tin K c.fB b (finProdFinEquiv.symm i)
  fR i p := c.rin K h₁ (ext i p) (finProdFinEquiv.symm i)
  dA a y := finFunctionFinEquiv fun k => c.dA (part K a k) fun j => y (dn K h₂ k j)
  dB b y := finFunctionFinEquiv fun k => c.dB (part K b k) fun j => y (dn K h₂ k j)
  mfA _ _ := measurable_const
  mfB _ _ := measurable_const
  mfR i := (c.measurable_rin K h₁ _).comp (measurable_ext i)
  mdA a := (measurable_of_countable _).comp (measurable_pi_iff.mpr fun k => (c.mdA _).comp
    (measurable_pi_iff.mpr fun j => measurable_pi_apply _))
  mdB b := (measurable_of_countable _).comp (measurable_pi_iff.mpr fun k => (c.mdB _).comp
    (measurable_pi_iff.mpr fun j => measurable_pi_apply _))

/-- Relay inputs of the overlapped code depend on the strict past only. -/
lemma rin_past (i : Fin ((K + 1) * m)) (y : V ((K + 1) * m)) :
    c.rin K h₁ (ext i (past i y)) (finProdFinEquiv.symm i) =
      c.rin K h₁ y (finProdFinEquiv.symm i) := by
  obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [Equiv.symm_apply_apply]
  refine Fin.cases ?_ (fun k => ?_) k
  · rfl
  · have e : ∀ j' : Fin n₁, ext (finProdFinEquiv (k.succ, j)) (past (finProdFinEquiv (k.succ, j)) y)
        (up K h₁ k j') = y (up K h₁ k j') := fun j' => by
      refine ext_past ?_ y
      rw [Fin.lt_def]
      have h := j'.2
      change (j' : ℕ) + m * (k : ℕ) < (j : ℕ) + m * ((k : ℕ) + 1)
      rw [Nat.mul_add, Nat.mul_one]; omega
    change pad (c.fR fun j' => ext _ (past _ y) (up K h₁ k j')) j = pad (c.fR fun j' => y (up K h₁ k j')) j
    simp only [e]

/-- Projection of messages and noises to copy `k`. -/
def pr (k : Fin K) (ω : (Fin (NA ^ K) × Fin (NB ^ K)) × Tr ((K + 1) * m)) : TPO n₁ n₂ NA NB :=
  ((part K ω.1.1 k, part K ω.1.2 k), (fun j => ω.2.1 (up K h₁ k j),
    (fun j => ω.2.2.1 (dn K h₂ k j), fun j => ω.2.2.2 (dn K h₂ k j))))

lemma mp_pr [NeZero NA] [NeZero NB] (k : Fin K) :
    MeasurePreserving (pr (NA := NA) (NB := NB) K h₁ h₂ k)
      (Code.law ((K + 1) * m) (NA ^ K) (NB ^ K)) (law n₁ n₂ NA NB) := by
  haveI : Nonempty (Fin (NA ^ K) × Fin (NB ^ K)) :=
    ⟨(⟨0, pow_pos (NeZero.pos NA) K⟩, ⟨0, pow_pos (NeZero.pos NB) K⟩)⟩
  let e : Fin (NA ^ K) × Fin (NB ^ K) ≃ (Fin NA × Fin NB) × ({j // j ≠ k} → Fin NA × Fin NB) :=
    ((Equiv.prodCongr finFunctionFinEquiv.symm finFunctionFinEquiv.symm).trans
      (Equiv.arrowProdEquivProdArrow (Fin K) (fun _ => Fin NA) (fun _ => Fin NB)).symm).trans
      (Equiv.funSplitAt k (Fin NA × Fin NB))
  have h : MeasurePreserving (fun q : Fin (NA ^ K) × Fin (NB ^ K) => (part K q.1 k, part K q.2 k))
      (unif _) (unif _) := mp_unif_fst.comp (mp_unif_equiv e)
  exact h.prod ((mp_gam_comp (up K h₁ k) (up_injective K h₁ k)).prod
    ((mp_gam_comp (dn K h₂ k) (dn_injective K h₂ k)).prod
      (mp_gam_comp (dn K h₂ k) (dn_injective K h₂ k))))

/-- Relay outputs of copy `k`. -/
lemma pipe_yR (ω : (Fin (NA ^ K) × Fin (NB ^ K)) × Tr ((K + 1) * m)) (k : Fin K) :
    (fun j => ((c.pipe K h₁ h₂).outputs ω.1 ω.2).1 (up K h₁ k j)) = c.yR (pr K h₁ h₂ k ω) := by
  funext j
  have h := ((c.pipe K h₁ h₂).outputs_spec ω.1 ω.2 (up K h₁ k j)).1
  have e : ∀ {N : ℕ} (f : Fin N → V n₁) (a : Fin (N ^ K)),
      tin K f a (finProdFinEquiv.symm (up K h₁ k j)) = f (part K a k) j := fun f a => by
    unfold up tin
    rw [Equiv.symm_apply_apply, Fin.lastCases_castSucc]
    exact pad_castLE h₁ _ j
  refine h.trans ?_
  change tin K c.fA ω.1.1 _ + tin K c.fB ω.1.2 _ + _ = _
  rw [e, e]; rfl

lemma pipe_relay (ω : (Fin (NA ^ K) × Fin (NB ^ K)) × Tr ((K + 1) * m)) (k : Fin K) (j : Fin n₂) :
    (c.pipe K h₁ h₂).fR (dn K h₂ k j) (past _ ((c.pipe K h₁ h₂).outputs ω.1 ω.2).1) =
      c.fR (c.yR (pr K h₁ h₂ k ω)) j := by
  change c.rin K h₁ (ext _ (past _ _)) _ = _
  rw [rin_past]
  unfold dn rin
  rw [Equiv.symm_apply_apply, Fin.cases_succ, c.pipe_yR K h₁ h₂ ω k]
  exact pad_castLE h₂ _ j

lemma pipe_yA (ω : (Fin (NA ^ K) × Fin (NB ^ K)) × Tr ((K + 1) * m)) (k : Fin K) :
    (fun j => ((c.pipe K h₁ h₂).outputs ω.1 ω.2).2.1 (dn K h₂ k j)) = c.yA (pr K h₁ h₂ k ω) := by
  funext j
  have h := ((c.pipe K h₁ h₂).outputs_spec ω.1 ω.2 (dn K h₂ k j)).2.1
  rw [c.pipe_relay K h₁ h₂ ω k j] at h
  exact h

lemma pipe_yB (ω : (Fin (NA ^ K) × Fin (NB ^ K)) × Tr ((K + 1) * m)) (k : Fin K) :
    (fun j => ((c.pipe K h₁ h₂).outputs ω.1 ω.2).2.2 (dn K h₂ k j)) = c.yB (pr K h₁ h₂ k ω) := by
  funext j
  have h := ((c.pipe K h₁ h₂).outputs_spec ω.1 ω.2 (dn K h₂ k j)).2.2
  rw [c.pipe_relay K h₁ h₂ ω k j] at h
  exact h

lemma pipe_errSet : (c.pipe K h₁ h₂).errSet ⊆ ⋃ k, pr K h₁ h₂ k ⁻¹' c.errSet := by
  intro ω hω
  by_contra hc
  simp only [Set.mem_iUnion, Set.mem_preimage, not_exists] at hc
  have h : ∀ k, c.dA (part K ω.1.1 k) (c.yA (pr K h₁ h₂ k ω)) = part K ω.1.2 k ∧
      c.dB (part K ω.1.2 k) (c.yB (pr K h₁ h₂ k ω)) = part K ω.1.1 k := fun k => by
    have := hc k
    simp only [errSet, Set.mem_setOf_eq, not_or, not_not] at this
    exact this
  refine hω.elim (fun h' => h' ?_) fun h' => h' ?_
  · change finFunctionFinEquiv (fun k => c.dA (part K ω.1.1 k) _) = ω.1.2
    rw [← finFunctionFinEquiv.apply_symm_apply ω.1.2]
    refine congrArg _ (funext fun k => ?_)
    rw [c.pipe_yA K h₁ h₂ ω k]; exact (h k).1
  · change finFunctionFinEquiv (fun k => c.dB (part K ω.1.2 k) _) = ω.1.1
    rw [← finFunctionFinEquiv.apply_symm_apply ω.1.1]
    refine congrArg _ (funext fun k => ?_)
    rw [c.pipe_yB K h₁ h₂ ω k]; exact (h k).2

lemma pipe_perr [NeZero NA] [NeZero NB] : (c.pipe K h₁ h₂).perr ≤ K * c.perr := by
  unfold Code.perr
  refine (measure_mono (c.pipe_errSet K h₁ h₂)).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have e : ∀ k, Code.law ((K + 1) * m) (NA ^ K) (NB ^ K) (pr K h₁ h₂ k ⁻¹' c.errSet) = c.perr :=
    fun k => (mp_pr K h₁ h₂ k).measure_preimage c.measurableSet_errSet.nullMeasurableSet
  simp only [e]
  simp

/-- Energy of an input that consists of one block per copy. -/
lemma pipe_energy [NeZero NA] [NeZero NB] {ℓ : ℕ} (hℓ : ℓ ≤ m) {s : ℝ} (hs : 0 ≤ s)
    {X : (Fin (NA ^ K) × Fin (NB ^ K)) × Tr ((K + 1) * m) → V ((K + 1) * m)}
    {F : TPO n₁ n₂ NA NB → V ℓ} (hF : Measurable F)
    (hX : ∀ ω, ∑ i, X ω i ^ 2 = ∑ k, nsq (F (pr K h₁ h₂ k ω)))
    (hE : ∫⁻ ω, ENNReal.ofReal (nsq (F ω)) ∂(law n₁ n₂ NA NB) ≤ ENNReal.ofReal (ℓ * s)) :
    ∫⁻ ω, ENNReal.ofReal (∑ i, X ω i ^ 2) ∂(Code.law ((K + 1) * m) (NA ^ K) (NB ^ K)) ≤
      ENNReal.ofReal (((K + 1) * m : ℕ) * s) := by
  have mF : Measurable fun ω => ENNReal.ofReal (nsq (F ω)) := (measurable_nsq.comp hF).ennreal_ofReal
  have e : ∀ ω, ENNReal.ofReal (∑ i, X ω i ^ 2) = ∑ k, ENNReal.ofReal (nsq (F (pr K h₁ h₂ k ω))) :=
    fun ω => by rw [hX, ENNReal.ofReal_sum_of_nonneg fun k _ => nsq_nonneg _]
  simp only [e]
  have mk : ∀ k ∈ Finset.univ, Measurable fun ω => ENNReal.ofReal (nsq (F (pr K h₁ h₂ k ω))) :=
    fun k _ => mF.comp (mp_pr (NA := NA) (NB := NB) K h₁ h₂ k).measurable
  rw [lintegral_finsetSum _ mk]
  have e2 : ∀ k, ∫⁻ ω, ENNReal.ofReal (nsq (F (pr K h₁ h₂ k ω)))
      ∂(Code.law ((K + 1) * m) (NA ^ K) (NB ^ K)) ≤ ENNReal.ofReal (ℓ * s) := fun k => by
    rw [(mp_pr K h₁ h₂ k).lintegral_comp mF]; exact hE
  refine (Finset.sum_le_sum fun k _ => e2 k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (ℓ : ℝ) ≤ m := by exact_mod_cast hℓ
  have h4 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  push_cast
  have h6 : (ℓ : ℝ) * s ≤ m * s := by gcongr
  have h7 : 0 ≤ (m : ℝ) * s := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h6 h5]

include h₁ in
lemma sum_tin {N : ℕ} (f : Fin N → V n₁) (a : Fin (N ^ K)) :
    ∑ i : Fin ((K + 1) * m), tin K f a (finProdFinEquiv.symm i) ^ 2 =
      ∑ k, nsq (f (part K a k)) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun q => tin K f a q ^ 2), Fintype.sum_prod_type,
    Fin.sum_univ_castSucc]
  have e1 : ∀ (k : Fin K) (j : Fin m), tin K f a (k.castSucc, j) = pad (f (part K a k)) j :=
    fun k j => by unfold tin; exact Fin.lastCases_castSucc ..
  have e2 : ∀ j : Fin m, tin K f a (Fin.last K, j) = 0 := fun j => by
    unfold tin; exact Fin.lastCases_last ..
  simp only [e1, e2, sum_pad h₁]
  simp

include h₂ in
lemma sum_rin (y : V ((K + 1) * m)) :
    ∑ i : Fin ((K + 1) * m), c.rin K h₁ y (finProdFinEquiv.symm i) ^ 2 =
      ∑ k, nsq (c.fR fun j => y (up K h₁ k j)) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun q => c.rin K h₁ y q ^ 2), Fintype.sum_prod_type,
    Fin.sum_univ_succ]
  have e1 : ∀ (k : Fin K) (j : Fin m), c.rin K h₁ y (k.succ, j) =
      pad (c.fR fun j => y (up K h₁ k j)) j := fun k j => rfl
  have e2 : ∀ j : Fin m, c.rin K h₁ y (0, j) = 0 := fun j => rfl
  simp only [e1, e2, sum_pad h₂]
  simp

lemma pipe_power [NeZero NA] [NeZero NB] {s : ℝ} (hs : 0 ≤ s) (hp : c.PowerLE s) :
    (c.pipe K h₁ h₂).PowerLE s := by
  refine ⟨pipe_energy K h₁ h₂ h₁ hs c.measurable_xA (fun ω => ?_) hp.A,
    pipe_energy K h₁ h₂ h₁ hs c.measurable_xB (fun ω => ?_) hp.B,
    pipe_energy K h₁ h₂ h₂ hs c.measurable_xR (fun ω => ?_) hp.R⟩
  · exact sum_tin K h₁ c.fA ω.1.1
  · exact sum_tin K h₁ c.fB ω.1.2
  · have e : ∀ i, (c.pipe K h₁ h₂).XR ((c.pipe K h₁ h₂).outputs ω.1 ω.2).1 i =
        c.rin K h₁ ((c.pipe K h₁ h₂).outputs ω.1 ω.2).1 (finProdFinEquiv.symm i) := fun i =>
      c.rin_past K h₁ i _
    simp only [e]
    rw [c.sum_rin K h₁ h₂]
    simp only [c.pipe_yR K h₁ h₂ ω]

end Pipe

end TwoPhase

/-! ### The exchange rate -/

/-- A two-phase code of total length `N`, with any split into two phases, with at least `2^{NR}`
messages per terminal, power `s` in each phase and error probability at most `ε`. -/
def GoodTwoPhase (s R ε : ℝ) (N : ℕ) : Prop :=
  ∃ (n₁ n₂ NA NB : ℕ) (c : TwoPhase n₁ n₂ NA NB), n₁ + n₂ = N ∧ (2 : ℝ) ^ (N * R) ≤ NA ∧
    (2 : ℝ) ^ (N * R) ≤ NB ∧ c.PowerLE s ∧ c.perr ≤ ENNReal.ofReal ε

/-- Achievability of an exchange rate, in bits per channel use of the whole block and per user. The
split into phases may depend on the block length. -/
def ExchangeRate (s R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, GoodTwoPhase s R ε N

set_option maxHeartbeats 1600000 in
/-- One code: the two bounds combined. -/
lemma two_phase_step {s xs : ℝ} (hs : 0 < s)
    (H : ∀ (n NA NB : ℕ) (c : Code n NA NB) (_ : NeZero NA) (_ : NeZero NB), 0 < n → c.PowerLE s →
      xs ≤ c.toSys.deficit s) (hx1 : xs ≤ Cap s) {R : ℝ} (hR : 0 ≤ R)
    (h : ExchangeRate s R) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    (1 - η) * (R * Real.log 2) * (Cap s - xs) + (1 - η) ^ 2 * (R * Real.log 2) * Cap s ≤
      Cap s * (Cap s - xs) + η := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < Cap s := by
    unfold Cap; have := Real.log_pos (by linarith : 1 < 1 + s); linarith
  set q := Cap s - xs with hq
  have hq0 : 0 ≤ q := by linarith
  set p := R * Real.log 2 with hp
  have hp0 : 0 ≤ p := mul_nonneg hR hl2.le
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / η)
  have hK0 : (0 : ℝ) < K₀ := lt_trans (by positivity) hK₀
  set K := K₀ with hKd
  have hKη : 1 ≤ K * η := by rw [div_lt_iff₀ h0] at hK₀; exact hK₀.le
  obtain ⟨N₀, hN₀⟩ := h (η / K) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (Real.log 2 * (q + Cap s) / η)
  obtain ⟨n₁, n₂, NA, NB, c, hsum, hA, hB, hP, he⟩ := hN₀ (N₀ + N₁ + 1) (by omega)
  set N := N₀ + N₁ + 1 with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
  have hNbig : Real.log 2 * (q + Cap s) ≤ N * η := by
    rw [div_le_iff₀ h0] at hN₁
    refine hN₁.trans ?_
    have : (N₁ : ℝ) ≤ N := by exact_mod_cast (by omega : N₁ ≤ N)
    gcongr
  haveI : NeZero NA := neZero_of_rate hA
  haveI : NeZero NB := neZero_of_rate hB
  have lA : N * p ≤ Real.log NA := by
    have := Real.log_le_log (by positivity) hA
    rw [Real.log_rpow two_pos] at this
    rw [hp]; linarith
  have lB : N * p ≤ Real.log NB := by
    have := Real.log_le_log (by positivity) hB
    rw [Real.log_rpow two_pos] at this
    rw [hp]; linarith
  have hε0 : 0 ≤ η / K := by positivity
  have hε1 : η / K ≤ η := div_le_self h0.le (by
    have : (1 : ℕ) ≤ K := by exact_mod_cast hK0
    exact_mod_cast this)
  -- the short phase
  have hNp : 0 ≤ (N : ℝ) * p := by positivity
  have short : (1 - η) * (N * p) ≤ Real.log 2 + (min n₁ n₂ : ℕ) * Cap s := by
    have a1 := c.uplink_le hs.le hε0 hP he
    have a2 := c.downlink_le hs.le hε0 hP he
    have b : ∀ {L : ℝ}, N * p ≤ L → (1 - η) * (N * p) ≤ (1 - η / K) * L := fun {L} hL => by
      have : 0 ≤ 1 - η / K := by linarith
      calc (1 - η) * (N * p) ≤ (1 - η / K) * (N * p) := by gcongr
        _ ≤ _ := by gcongr
    rcases le_total n₁ n₂ with hle | hle
    · rw [min_eq_left hle]; exact (b lA).trans a1
    · rw [min_eq_right hle]; exact (b lB).trans a2
  -- the long phase
  set m := max n₁ n₂ with hm
  have hm0 : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hn : 0 < (K + 1) * m := by positivity
  have hnr : (0 : ℝ) < ((K + 1) * m : ℕ) := by exact_mod_cast hn
  let ρ : ℝ := K * (N * R) / ((K + 1) * m : ℕ)
  have hρ : (((K + 1) * m : ℕ) : ℝ) * ρ = K * (N * R) := by
    simp only [ρ]; field_simp
  have rate : ∀ {A : ℕ}, (2 : ℝ) ^ (N * R) ≤ A → (2 : ℝ) ^ ((((K + 1) * m : ℕ) : ℝ) * ρ) ≤
      (A ^ K : ℕ) := fun {A} hA => by
    rw [hρ, mul_comm (K : ℝ), Real.rpow_mul two_pos.le, Real.rpow_natCast, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hA K
  haveI : NeZero (NA ^ K) := ⟨pow_ne_zero _ (NeZero.ne NA)⟩
  haveI : NeZero (NB ^ K) := ⟨pow_ne_zero _ (NeZero.ne NB)⟩
  have hPp := c.pipe_power K (le_max_left n₁ n₂) (le_max_right n₁ n₂) hs.le hP
  have hEp : (c.pipe K (le_max_left n₁ n₂) (le_max_right n₁ n₂)).perr ≤ ENNReal.ofReal η := by
    refine (c.pipe_perr K _ _).trans ((mul_le_mul' le_rfl he).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hK0.le, mul_div_cancel₀ _ hK0.ne']
  have d1 := H _ _ _ (c.pipe K (le_max_left n₁ n₂) (le_max_right n₁ n₂)) inferInstance inferInstance
    hn hPp
  have d2 := (c.pipe K (le_max_left n₁ n₂) (le_max_right n₁ n₂)).deficit_le (s := s) hn h0.le h1.le
    (rate hA) (rate hB) hEp
  rw [min_self] at d2
  have d3 : (1 - η) * (ρ * Real.log 2) ≤ q + Real.log 2 / ((K + 1) * m : ℕ) := by
    rw [hq]; linarith
  have d4 : (1 - η) * (K * (N * p)) ≤ ((K + 1) * m : ℕ) * q + Real.log 2 := by
    have := mul_le_mul_of_nonneg_left d3 hnr.le
    rw [mul_add, mul_div_cancel₀ _ hnr.ne'] at this
    calc (1 - η) * (K * (N * p)) = (1 - η) * ((((K + 1) * m : ℕ) * ρ) * Real.log 2) := by
          rw [hρ, hp]; ring
      _ = ((K + 1) * m : ℕ) * ((1 - η) * (ρ * Real.log 2)) := by ring
      _ ≤ _ := this
  have long : (1 - η) ^ 2 * (N * p) ≤ m * q + Real.log 2 := by
    push_cast at d4
    have e1 : (1 - η) * (K + 1) ≤ K := by nlinarith
    have e2 : 0 ≤ (1 - η) * (N * p) := mul_nonneg (by linarith) hNp
    have e3 := mul_le_mul_of_nonneg_left e1 e2
    have e5 : 0 ≤ (K : ℝ) * Real.log 2 := mul_nonneg hK0.le hl2.le
    have e4 : ((K : ℝ) + 1) * ((1 - η) ^ 2 * (N * p)) ≤ (K + 1) * (m * q + Real.log 2) :=
      calc ((K : ℝ) + 1) * ((1 - η) ^ 2 * (N * p))
          = (1 - η) * (N * p) * ((1 - η) * (K + 1)) := by ring
        _ ≤ (1 - η) * (N * p) * K := e3
        _ = (1 - η) * (K * (N * p)) := by ring
        _ ≤ (K + 1) * m * q + Real.log 2 := d4
        _ ≤ (K + 1) * m * q + Real.log 2 + K * Real.log 2 := le_add_of_nonneg_right e5
        _ = _ := by ring
    exact le_of_mul_le_mul_left e4 (by positivity)
  -- combination
  have hmm : ((min n₁ n₂ : ℕ) : ℝ) + m = N := by
    rw [hm]; exact_mod_cast (min_add_max n₁ n₂).trans hsum
  have f1 := mul_le_mul_of_nonneg_right short hq0
  have f2 := mul_le_mul_of_nonneg_right long hc.le
  have f3 : N * ((1 - η) * p * q + (1 - η) ^ 2 * p * Cap s) ≤ N * (Cap s * q + η) := by
    have : ((min n₁ n₂ : ℕ) : ℝ) * Cap s * q + m * q * Cap s = N * (Cap s * q) := by
      rw [← hmm]; ring
    have g1 : N * ((1 - η) * p * q + (1 - η) ^ 2 * p * Cap s) =
        (1 - η) * (N * p) * q + (1 - η) ^ 2 * (N * p) * Cap s := by ring
    have g2 : (Real.log 2 + ((min n₁ n₂ : ℕ) : ℝ) * Cap s) * q + (m * q + Real.log 2) * Cap s =
        ((min n₁ n₂ : ℕ) : ℝ) * Cap s * q + m * q * Cap s + Real.log 2 * (q + Cap s) := by ring
    have g3 : (N : ℝ) * (Cap s * q + η) = N * (Cap s * q) + N * η := by ring
    rw [g1, g3]
    linarith
  exact le_of_mul_le_mul_left f3 hNpos

/-- If every full-duplex code has deficit at least `x⋆`, then every exchange rate of the two-phase
channel is at most `c (c - x⋆) / ((2c - x⋆) ln 2)` with `c = C(S)`. -/
theorem two_phase_converse {s xs : ℝ} (hs : 0 < s)
    (H : ∀ (n NA NB : ℕ) (c : Code n NA NB) (_ : NeZero NA) (_ : NeZero NB), 0 < n → c.PowerLE s →
      xs ≤ c.toSys.deficit s) (hx1 : xs ≤ Cap s) {R : ℝ} (h : ExchangeRate s R) :
    R ≤ Cap s * (Cap s - xs) / ((2 * Cap s - xs) * Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < Cap s := by
    unfold Cap; have := Real.log_pos (by linarith : 1 < 1 + s); linarith
  have hd : 0 < 2 * Cap s - xs := by linarith
  have hq0 : 0 ≤ Cap s - xs := by linarith
  rcases le_or_gt R 0 with hR | hR
  · exact hR.trans (by positivity)
  have key : (R * Real.log 2) * (Cap s - xs) + (R * Real.log 2) * Cap s ≤
      Cap s * (Cap s - xs) := by
    have hl : Filter.Tendsto (fun η : ℝ => Cap s * (Cap s - xs) + η -
        ((1 - η) * (R * Real.log 2) * (Cap s - xs) + (1 - η) ^ 2 * (R * Real.log 2) * Cap s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Cap s * (Cap s - xs) + 0 -
        ((1 - 0) * (R * Real.log 2) * (Cap s - xs) + (1 - 0) ^ 2 * (R * Real.log 2) * Cap s))) := by
      have hcont : Continuous fun η : ℝ => Cap s * (Cap s - xs) + η -
        ((1 - η) * (R * Real.log 2) * (Cap s - xs) + (1 - η) ^ 2 * (R * Real.log 2) * Cap s) := by
        fun_prop
      exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto hl (b := 0) (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with η hη
      have := two_phase_step hs H hx1 hR.le h hη.1 hη.2
      linarith)
    linarith
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- No full-duplex code can have a deficit bound above `C(S)`: the empty code has deficit `C(S)`. -/
lemma le_Cap_of_deficit {s xs : ℝ}
    (H : ∀ (n NA NB : ℕ) (c : Code n NA NB) (_ : NeZero NA) (_ : NeZero NB), 0 < n → c.PowerLE s →
      xs ≤ c.toSys.deficit s) : xs ≤ Cap s := by
  have h := converse_of_deficit H (RA := 0) (RB := 0) fun ε hε n₀ => by
    obtain ⟨n₁, h1⟩ := achievable_nonpos s le_rfl le_rfl ε hε
    exact ⟨max n₀ n₁, le_max_left _ _, h1 _ (le_max_right _ _)⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [min_self, cutset_eq, ← sub_div] at h
  have := (le_div_iff₀ hl2).1 h
  linarith

/-- **The two-phase cut-set bound `¼ log₂(1+S)` is not tight.** -/
theorem two_phase_not_tight (hT : GaussianT2) (hL : GaussianLogSobolev) {s : ℝ} (hs : 0 < s) :
    (∀ D : Design, D.Adm → ∀ xs : ℝ, D.r s xs < Gf s xs / (2 * D.K) →
      ∀ R, ExchangeRate s R → R ≤ Cap s * (Cap s - xs) / ((2 * Cap s - xs) * Real.log 2)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ R, ExchangeRate s R → R ≤ 1 / 4 * Real.logb 2 (1 + s) - δ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < Cap s := by
    unfold Cap; have := Real.log_pos (by linarith : 1 < 1 + s); linarith
  have A : ∀ D : Design, D.Adm → ∀ xs : ℝ, D.r s xs < Gf s xs / (2 * D.K) → xs ≤ Cap s ∧
      ∀ R, ExchangeRate s R → R ≤ Cap s * (Cap s - xs) / ((2 * Cap s - xs) * Real.log 2) := by
    intro D hD xs hv
    have H := fun (n NA NB : ℕ) (c : Code n NA NB) (h1 : NeZero NA) (h2 : NeZero NB) (hn : 0 < n)
      (hP : c.PowerLE s) => (lt_deficit hT hL hs D hD hv n NA NB c h1 h2 hn hP).le
    exact ⟨le_Cap_of_deficit H, fun R hR => two_phase_converse hs H (le_Cap_of_deficit H) hR⟩
  refine ⟨fun D hD xs hv => (A D hD xs hv).2, ?_⟩
  obtain ⟨D, xs, hD, hx, hv⟩ := Design.exists_violation hs
  obtain ⟨h1, h2⟩ := A D hD xs hv
  have hd : 0 < 2 * Cap s - xs := by linarith
  refine ⟨Cap s * xs / (2 * (2 * Cap s - xs) * Real.log 2), by positivity, fun R hR => ?_⟩
  refine (h2 R hR).trans (le_of_eq ?_)
  have e : 1 / 4 * Real.logb 2 (1 + s) = Cap s / (2 * Real.log 2) := by
    unfold Cap Real.logb; ring
  have key : ∀ C d l : ℝ, d ≠ 0 → l ≠ 0 →
      C * (d - C) / (d * l) = C / (2 * l) - C * (2 * C - d) / (2 * d * l) := fun C d l h1 h2 => by
    field_simp
    ring
  have k := key (Cap s) (2 * Cap s - xs) (Real.log 2) hd.ne' hl2.ne'
  rw [show 2 * Cap s - xs - Cap s = Cap s - xs by ring,
    show 2 * Cap s - (2 * Cap s - xs) = xs by ring] at k
  rw [e, k]

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
