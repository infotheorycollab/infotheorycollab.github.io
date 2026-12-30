import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.GmCell
import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.GmEpi
import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.Disc

/-!
# Conditional (sub-)densities along a history
-/

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov
namespace GM
open TG

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- `ρ` is a sub-density of `X` on the event `A`. -/
def IsDensOn (μ : Measure Ω) (A : Set Ω) (X : Ω → ℝ) (ρ : ℝ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ≥0∞, Measurable f → ∫⁻ ω in A, f (X ω) ∂μ = ∫⁻ x, ENNReal.ofReal (ρ x) * f x

/-- Regular sub-densities: measurable, with values in `[0,1]`. -/
structure Reg (ρ : ℝ → ℝ) : Prop where
  meas : Measurable ρ
  nonneg : ∀ x, 0 ≤ ρ x
  le_one : ∀ x, ρ x ≤ 1

/-- Facts about a regular sub-density of a square-integrable variable. -/
lemma dens_facts {A : Set Ω} {X : Ω → ℝ} (hX : Measurable X) (hX2 : Integrable (fun ω => X ω ^ 2) μ)
    {ρ : ℝ → ℝ} (hr : Reg ρ) (hd : IsDensOn μ A X ρ) :
    Integrable ρ ∧ Integrable (fun x => x ^ 2 * ρ x) ∧ ∫ x, ρ x = μ.real A := by
  have h0 : ∫⁻ x, ENNReal.ofReal (ρ x) = μ A := by
    have := hd (fun _ => 1) measurable_const
    simpa using this.symm
  have hi : Integrable ρ := by
    refine ⟨hr.meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hr.nonneg), h0]
    exact measure_lt_top _ _
  refine ⟨hi, ⟨((measurable_id.pow_const 2).mul hr.meas).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
      mul_nonneg (sq_nonneg x) (hr.nonneg x))]
    have h2 := hd (fun x => ENNReal.ofReal (x ^ 2)) (by fun_prop)
    have e : ∀ x : ℝ, ENNReal.ofReal (x ^ 2 * ρ x) = ENNReal.ofReal (ρ x) * ENNReal.ofReal (x ^ 2) := by
      intro x; rw [mul_comm, ENNReal.ofReal_mul (hr.nonneg x)]
    simp_rw [e]
    rw [← h2]
    refine (setLIntegral_le_lintegral _ _).trans_lt ?_
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)).1 hX2.2
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hr.nonneg)
      hr.meas.aestronglyMeasurable, h0]; rfl

/-- Existence of a regular sub-density on every event, when the law of `X` has density at most one. -/
lemma exists_dens {X : Ω → ℝ} (hX : Measurable X) (hlaw : μ.map X ≤ volume) {A : Set Ω}
    (hA : MeasurableSet A) : ∃ ρ, Reg ρ ∧ IsDensOn μ A X ρ := by
  set ν := (μ.restrict A).map X with hν
  have hle : ν ≤ volume := by
    refine le_trans ?_ hlaw
    refine Measure.le_iff.2 fun B hB => ?_
    rw [hν, Measure.map_apply hX hB, Measure.map_apply hX hB]
    exact Measure.restrict_apply_le _ _
  have hfin : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hac : ν ≪ volume := Measure.absolutelyContinuous_of_le hle
  set g := ν.rnDeriv volume with hg
  have hgm : Measurable g := Measure.measurable_rnDeriv _ _
  have hg1 : g ≤ᵐ[volume] 1 := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hgm fun s hs _ => ?_
    have : ∫⁻ x in s, g x = ν s := by
      rw [hg, Measure.setLIntegral_rnDeriv hac]
    rw [this]; simpa using hle s
  refine ⟨fun x => min (g x).toReal 1, ⟨hgm.ennreal_toReal.min measurable_const,
    fun x => le_min ENNReal.toReal_nonneg zero_le_one, fun x => min_le_right _ _⟩, fun f hf => ?_⟩
  have h1 : ∫⁻ ω in A, f (X ω) ∂μ = ∫⁻ x, f x ∂ν := by rw [hν, lintegral_map hf hX]
  rw [h1, ← Measure.withDensity_rnDeriv_eq ν volume hac,
    lintegral_withDensity_eq_lintegral_mul _ hgm hf]
  refine lintegral_congr_ae (hg1.mono fun x hx => ?_)
  simp only [Pi.mul_apply]
  congr 1
  have hx1 : g x ≤ 1 := hx
  have hx2 : (g x).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hx1; simpa using this
  rw [min_eq_left hx2, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx1)]

/-- Density of `aX + W` on the event `A`. -/
noncomputable def next (μ : Measure Ω) (a : ℝ) (A : Set Ω) (X : Ω → ℝ) (y : ℝ) : ℝ :=
  ∫ ω in A, φ (y - a * X ω) ∂μ

lemma measurable_φ : Measurable φ := continuous_φ.measurable

lemma integrable_φX {a : ℝ} {X : Ω → ℝ} (hX : Measurable X) (A : Set Ω) (y : ℝ) :
    Integrable (fun ω => φ (y - a * X ω)) (μ.restrict A) := by
  refine Integrable.of_bound (C := 1)
    (measurable_φ.comp (measurable_const.sub (hX.const_mul a))).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [norm_eq_abs, abs_of_pos (φ_pos _)]; exact φ_le_one _

lemma next_reg {a : ℝ} {X : Ω → ℝ} (hX : Measurable X) (A : Set Ω) : Reg (next μ a A X) := by
  refine ⟨?_, fun y => integral_nonneg fun ω => (φ_pos _).le, fun y => ?_⟩
  · have hm : Measurable (Function.uncurry fun (y : ℝ) (ω : Ω) => φ (y - a * X ω)) :=
      measurable_φ.comp (measurable_fst.sub ((hX.comp measurable_snd).const_mul a))
    exact (hm.stronglyMeasurable.integral_prod_right (ν := μ.restrict A)).measurable
  · unfold next
    calc ∫ ω in A, φ (y - a * X ω) ∂μ ≤ ∫ ω in A, (1 : ℝ) ∂μ :=
          integral_mono (integrable_φX hX A y) (integrable_const _) fun ω => φ_le_one _
      _ ≤ 1 := by simp [measureReal_le_one]

/-- `next` in terms of a sub-density of `X`. -/
lemma next_eq_push {a : ℝ} {X : Ω → ℝ} (hX : Measurable X) {A : Set Ω} {ρ : ℝ → ℝ} (hr : Reg ρ)
    (hd : IsDensOn μ A X ρ) (y : ℝ) : next μ a A X y = push a ρ y := by
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (φ (y - a * x)) :=
    (measurable_φ.comp (by fun_prop)).ennreal_ofReal
  have h := hd _ hm
  have m1 : Measurable fun ω => φ (y - a * X ω) :=
    measurable_φ.comp (measurable_const.sub (hX.const_mul a))
  have m2 : Measurable fun x : ℝ => ρ x * φ (y - a * x) :=
    hr.meas.mul (measurable_φ.comp (by fun_prop))
  have g1 := integral_eq_lintegral_of_nonneg_ae (μ := μ.restrict A)
    (Eventually.of_forall fun ω => (φ_pos (y - a * X ω)).le) m1.aestronglyMeasurable
  have g2 := integral_eq_lintegral_of_nonneg_ae (μ := volume)
    (Eventually.of_forall fun x => mul_nonneg (hr.nonneg x) (φ_pos (y - a * x)).le)
    m2.aestronglyMeasurable
  unfold next push
  rw [g1, g2, h]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (hr.nonneg x)]

/-- Semi-log-convexity of the predictive density. -/
lemma next_slc {a : ℝ} {X : Ω → ℝ} (hX : Measurable X) {A : Set Ω} (hA : μ A ≠ 0) :
    ∃ g : ℝ → ℝ, ConvexOn ℝ Set.univ g ∧ ∀ y, next μ a A X y = exp (g y - y ^ 2 / 2) := by
  have hpos : ∀ y, 0 < next μ a A X y := by
    intro y
    unfold next
    rw [integral_pos_iff_support_of_nonneg (fun ω => (φ_pos _).le) (integrable_φX hX A y)]
    have : Function.support (fun ω => φ (y - a * X ω)) = Set.univ := by
      ext ω; simp [(φ_pos (y - a * X ω)).ne']
    rw [this, Measure.restrict_apply_univ]; exact pos_iff_ne_zero.2 hA
  refine ⟨fun y => log (next μ a A X y) + y ^ 2 / 2, ⟨convex_univ, ?_⟩, fun y => ?_⟩
  · intro x _ y _ s t hs ht hst
    simp only [smul_eq_mul]
    set Mx := next μ a A X x
    set My := next μ a A X y
    have hx := hpos x
    have hy := hpos y
    set z := s * x + t * y with hz
    -- pointwise weighted AM-GM
    have hpt : ∀ ω, φ (z - a * X ω) ≤ exp (s * log Mx + t * log My + (s * x ^ 2 + t * y ^ 2 - z ^ 2) / 2)
        * (s * (φ (x - a * X ω) / Mx) + t * (φ (y - a * X ω) / My)) := by
      intro ω
      set u := a * X ω
      have h1 := convexOn_exp.2 (Set.mem_univ (-(x - u) ^ 2 / 2 - log Mx))
        (Set.mem_univ (-(y - u) ^ 2 / 2 - log My)) hs ht hst
      simp only [smul_eq_mul] at h1
      have e1 : exp (-(x - u) ^ 2 / 2 - log Mx) = exp (-(x - u) ^ 2 / 2) / Mx := by
        rw [exp_sub, exp_log hx]
      have e2 : exp (-(y - u) ^ 2 / 2 - log My) = exp (-(y - u) ^ 2 / 2) / My := by
        rw [exp_sub, exp_log hy]
      rw [e1, e2] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (inv_nonneg.2 (sqrt_nonneg (2 * π)))
        (exp_pos (s * log Mx + t * log My + (s * x ^ 2 + t * y ^ 2 - z ^ 2) / 2)).le)
      rw [φ_eq, φ_eq, φ_eq]
      refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
      · rw [mul_assoc, ← exp_add]; congr 2
        have : t = 1 - s := by linarith
        rw [hz]; subst this; ring
      · ring
    obtain ⟨i3, e3⟩ := lin2 (ν := μ.restrict A)
      (F := fun ω => s * (φ (x - a * X ω) / Mx) + t * (φ (y - a * X ω) / My))
      (a := s / Mx) (b := t / My) (integrable_φX (μ := μ) (a := a) hX A x)
      (integrable_φX (μ := μ) (a := a) hX A y) fun ω => by ring
    have e4 : s / Mx * (∫ ω in A, φ (x - a * X ω) ∂μ) + t / My * (∫ ω in A, φ (y - a * X ω) ∂μ)
        = 1 := by
      change s / Mx * Mx + t / My * My = 1
      rw [div_mul_cancel₀ _ hx.ne', div_mul_cancel₀ _ hy.ne', hst]
    have hI := integral_mono (integrable_φX (μ := μ) (a := a) hX A z) (i3.const_mul _) hpt
    rw [integral_const_mul, e3, e4, mul_one] at hI
    have h3 := log_le_log (hpos z) hI
    rw [log_exp] at h3
    linarith
  · rw [add_sub_cancel_right, exp_log (hpos y)]

/-- `next` is the sub-density of the next sample. -/
lemma next_dens {a : ℝ} {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {X X' : Ω → ℝ} (hX : Measurable X) (hX' : Measurable X') {H : Ω → S} (hH : Measurable H)
    (hW : μ.map (fun ω => X' ω - a * X ω) = gaussianReal 0 1)
    (hind : IndepFun (fun ω => (X ω, H ω)) (fun ω => X' ω - a * X ω) μ) (s : S) :
    IsDensOn μ (H ⁻¹' {s}) X' (next μ a (H ⁻¹' {s}) X) := by
  intro f hf
  set W : Ω → ℝ := fun ω => X' ω - a * X ω with hWdef
  have hWm : Measurable W := hX'.sub (hX.const_mul a)
  set A := H ⁻¹' {s}
  have hA : MeasurableSet A := hH (measurableSet_singleton s)
  -- integrate out the innovation
  set G : (ℝ × S) × ℝ → ℝ≥0∞ := fun z => (Set.univ ×ˢ {s} : Set (ℝ × S)).indicator
    (fun _ => f (a * z.1.1 + z.2)) z.1 with hG
  have hGm : Measurable G := by
    have h1 : Measurable fun z : (ℝ × S) × ℝ => f (a * z.1.1 + z.2) := hf.comp (by fun_prop)
    have : G = ((Set.univ ×ˢ {s} : Set (ℝ × S)) ×ˢ (Set.univ : Set ℝ)).indicator
        fun z => f (a * z.1.1 + z.2) := by
      funext z
      by_cases hz : z.1 ∈ (Set.univ ×ˢ {s} : Set (ℝ × S))
      · have hz2 : z ∈ ((Set.univ ×ˢ {s} : Set (ℝ × S)) ×ˢ (Set.univ : Set ℝ)) := ⟨hz, trivial⟩
        simp only [hG]
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz2]
      · have hz2 : z ∉ ((Set.univ ×ˢ {s} : Set (ℝ × S)) ×ˢ (Set.univ : Set ℝ)) := fun h' => hz h'.1
        simp only [hG]
        rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz2]
    rw [this]
    exact h1.indicator ((MeasurableSet.univ.prod (measurableSet_singleton s)).prod MeasurableSet.univ)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hH).aemeasurable
    hWm.aemeasurable).1 hind
  have h1 : ∫⁻ ω in A, f (X' ω) ∂μ = ∫⁻ ω, G ((X ω, H ω), W ω) ∂μ := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun ω => ?_
    by_cases hω : H ω = s
    · have h2 : ω ∈ A := hω
      have h3 : (X ω, H ω) ∈ (Set.univ ×ˢ {s} : Set (ℝ × S)) := ⟨trivial, hω⟩
      simp only [hG]
      rw [Set.indicator_of_mem h2, Set.indicator_of_mem h3]
      congr 1; simp only [hWdef]; ring
    · have h2 : ω ∉ A := hω
      have h3 : (X ω, H ω) ∉ (Set.univ ×ˢ {s} : Set (ℝ × S)) := fun h => hω h.2
      simp only [hG]
      rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]
  have hφm : Measurable fun x : ℝ => ENNReal.ofReal (φ x) := measurable_φ.ennreal_ofReal
  have hgauss : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ w, g w ∂(gaussianReal 0 1) = ∫⁻ w, ENNReal.ofReal (φ w) * g w := by
    intro g hg
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hg]
    refine lintegral_congr fun w => ?_
    simp only [Pi.mul_apply, gaussianPDF]
    congr 2
    rw [φ_eq]; unfold gaussianPDFReal; simp
  have h2 : ∫⁻ ω, G ((X ω, H ω), W ω) ∂μ
      = ∫⁻ ω in A, (∫⁻ y : ℝ, ENNReal.ofReal (φ (y - a * X ω)) * f y) ∂μ := by
    rw [← lintegral_map (μ := μ) (g := fun ω => ((X ω, H ω), W ω)) hGm
      ((hX.prodMk hH).prodMk hWm), hmap, lintegral_prod _ hGm.aemeasurable,
      lintegral_map hGm.lintegral_prod_right' (hX.prodMk hH), hW, ← lintegral_indicator hA]
    refine lintegral_congr fun ω => ?_
    by_cases hω : H ω = s
    · have h2 : ω ∈ A := hω
      have h3 : (X ω, H ω) ∈ (Set.univ ×ˢ {s} : Set (ℝ × S)) := ⟨trivial, hω⟩
      rw [Set.indicator_of_mem h2]
      simp only [hG, Set.indicator_of_mem h3]
      rw [hgauss (fun w => f (a * X ω + w)) (hf.comp (measurable_const.add measurable_id))]
      rw [← lintegral_sub_right_eq_self (fun w => ENNReal.ofReal (φ w) * f (a * X ω + w)) (a * X ω)]
      refine lintegral_congr fun y => ?_
      congr 2; ring
    · have h2 : ω ∉ A := hω
      have h3 : (X ω, H ω) ∉ (Set.univ ×ˢ {s} : Set (ℝ × S)) := fun h => hω h.2
      rw [Set.indicator_of_notMem h2]
      simp only [hG, Set.indicator_of_notMem h3, lintegral_zero]
  have hjoint : Measurable (Function.uncurry fun (ω : Ω) (y : ℝ) =>
      ENNReal.ofReal (φ (y - a * X ω)) * f y) :=
    (hφm.comp (measurable_snd.sub ((hX.comp measurable_fst).const_mul a))).mul
      (hf.comp measurable_snd)
  rw [h1, h2, lintegral_lintegral_swap hjoint.aemeasurable]
  refine lintegral_congr fun y => ?_
  have m1 : Measurable fun ω => ENNReal.ofReal (φ (y - a * X ω)) :=
    hφm.comp (measurable_const.sub (hX.const_mul a))
  rw [lintegral_mul_const _ m1]
  congr 1
  unfold next
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_φX hX A y)
    (Eventually.of_forall fun ω => (φ_pos _).le)]

/-- Subadditivity of `-t log t` over countable sums. -/
lemma eta_subadd {κ : Type*} {r : κ → ℝ} {ρ : ℝ} (h0 : ∀ k, 0 ≤ r k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h : ENNReal.ofReal ρ = ∑' k, ENNReal.ofReal (r k)) :
    ENNReal.ofReal (negMulLog ρ) ≤ ∑' k, ENNReal.ofReal (negMulLog (r k)) := by
  have hl : 0 ≤ -log ρ := neg_nonneg.2 (log_nonpos hρ0 hρ1)
  have e : ENNReal.ofReal (negMulLog ρ) = ENNReal.ofReal (-log ρ) * ENNReal.ofReal ρ := by
    rw [← ENNReal.ofReal_mul hl]; congr 1; simp only [negMulLog]; ring
  rw [e, h, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← ENNReal.ofReal_mul hl]
  refine ENNReal.ofReal_le_ofReal ?_
  have hk : r k ≤ ρ := by
    have h1 : ENNReal.ofReal (r k) ≤ ENNReal.ofReal ρ := by rw [h]; exact ENNReal.le_tsum (f := fun k => ENNReal.ofReal (r k)) k
    exact (ENNReal.ofReal_le_ofReal_iff hρ0).1 h1
  rcases eq_or_lt_of_le (h0 k) with h2 | h2
  · rw [← h2]; simp
  · have := log_le_log h2 hk
    simp only [negMulLog]; nlinarith

end GM
end InfoTheory.PaperProofs.CausalRdGaussMarkov
