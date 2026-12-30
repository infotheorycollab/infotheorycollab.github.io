import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Dependence

/-! One arm of the converse: a test density for the transcript and one probe. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

/-- Relabelling the observation does not change the conditional entropy. -/
lemma condEnt_obs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Type*} [Fintype M] [Nonempty M] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    {𝒪 𝒪' : Type*} [MeasurableSpace 𝒪] [MeasurableSpace 𝒪'] {U : Ω → M} {O : Ω → 𝒪}
    (hU : Measurable U) (hO : Measurable O) {f : 𝒪 → 𝒪'} {g : 𝒪' → 𝒪} (hf : Measurable f)
    (hg : Measurable g) (h : ∀ o, g (f o) = o) :
    condEnt μ U (fun ω => f (O ω)) = condEnt μ U O := by
  apply le_antisymm
  · have hfO : Measurable fun ω => f (O ω) := hf.comp hO
    have h1 : condEnt μ U (fun ω => f (O ω)) ≤ condEnt μ U (fun ω => g (f (O ω))) :=
      condEnt_le_comp (μ := μ) (O := fun ω => f (O ω)) hU hfO hg
    simpa only [h] using h1
  · exact condEnt_le_comp hU hO hf

namespace Sys

variable {ι κ : Type*} {n : ℕ}

/-- The code with the relay map precomposed with the affine map `w ↦ w - λ(r + α w)`. -/
def tw (S : Sys ι κ n) (l α : ℝ) (r : V n) : Sys ι κ n where
  xA := S.xA
  xB := S.xB
  xR w := S.xR (w - l • (r + α • w))
  mA := S.mA
  mB := S.mB
  mR := S.mR.comp (by fun_prop)
  cA := S.cA
  cB := S.cB
  cR i y y' h := S.cR i _ _ fun t ht => by simp [h t ht]

variable [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype κ]
  [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
/-- The test density of one arm integrates to one. -/
lemma lintegral_test (S : Sys ι κ n) (l α : ℝ) {v u : ℝ} (hv : 0 < v) (hu : 0 < u)
    {f : V n × V n → V n} (hf : Measurable f) (cf : ∀ i d d', AgreeD i d d' → f d i = f d' i) :
    ∫⁻ p : Tr n × V n, ENNReal.ofReal (gd v (p.1.1 + l • p.2 - f p.1.2) *
      gd u (p.2 - α • (p.1.1 + l • p.2)) * S.G p.1.1 p.1.2)
      ∂((volume : Measure (Tr n)).prod volume) = 1 := by
  let Φ : V n → V n → V n × V n → ℝ≥0∞ := fun w t d =>
    ENNReal.ofReal (gd v (w - f d) * gd u (t - α • w) * S.G (w - l • t) d)
  have hG := S.measurable_G
  have hΦ : ∀ {β : Type} [MeasurableSpace β] {w t : β → V n} {d : β → V n × V n},
      Measurable w → Measurable t → Measurable d → Measurable fun b => Φ (w b) (t b) (d b) := by
    intro β _ w t d hw ht hd
    have k1 : Measurable fun b => (w b - l • t b, d b) :=
      (hw.fun_sub (ht.fun_const_smul l)).prodMk hd
    have h1 : Measurable fun b => S.G (w b - l • t b) (d b) :=
      Measurable.comp (g := fun p : V n × V n × V n => S.G p.1 p.2)
        (f := fun b => (w b - l • t b, d b)) hG k1
    have k2 : Measurable fun b => f (d b) := hf.comp hd
    have h2 : Measurable fun b => gd v (w b - f (d b)) :=
      Measurable.comp (g := gd v) (f := fun b => w b - f (d b)) (measurable_gd v) (hw.fun_sub k2)
    have h3 : Measurable fun b => gd u (t b - α • w b) :=
      Measurable.comp (g := gd u) (f := fun b => t b - α • w b) (measurable_gd u)
        (ht.fun_sub (hw.fun_const_smul α))
    exact ((h2.fun_mul h3).fun_mul h1).ennreal_ofReal
  have e0 : ∀ p : Tr n × V n, ENNReal.ofReal (gd v (p.1.1 + l • p.2 - f p.1.2) *
      gd u (p.2 - α • (p.1.1 + l • p.2)) * S.G p.1.1 p.1.2) = Φ (p.1.1 + l • p.2) p.2 p.1.2 := by
    intro p; simp only [Φ, add_sub_cancel_right]
  simp only [e0]
  have m1 : Measurable fun p : Tr n × V n => Φ (p.1.1 + l • p.2) p.2 p.1.2 :=
    hΦ (by fun_prop) (by fun_prop) (by fun_prop)
  rw [lintegral_prod_symm _ m1.aemeasurable]
  have e1 : ∀ t : V n, ∫⁻ o : Tr n, Φ (o.1 + l • t) t o.2 = ∫⁻ o : Tr n, Φ o.1 t o.2 := by
    intro t
    have k1 : Measurable fun o : Tr n => Φ (o.1 + l • t) t o.2 :=
      hΦ (by fun_prop) (by fun_prop) (by fun_prop)
    have k2 : Measurable fun o : Tr n => Φ o.1 t o.2 :=
      hΦ (by fun_prop) (by fun_prop) (by fun_prop)
    change ∫⁻ o : V n × (V n × V n), _ ∂(volume.prod volume) =
      ∫⁻ o : V n × (V n × V n), _ ∂(volume.prod volume)
    rw [lintegral_prod_symm _ k1.aemeasurable, lintegral_prod_symm _ k2.aemeasurable]
    exact lintegral_congr fun d => lintegral_add_right_eq_self (fun w => Φ w t d) (l • t)
  simp only [e1]
  have m2 : Measurable fun q : V n × Tr n => Φ q.2.1 q.1 q.2.2 :=
    hΦ (by fun_prop) (by fun_prop) (by fun_prop)
  rw [lintegral_lintegral_swap (f := fun (t : V n) (o : Tr n) => Φ o.1 t o.2) m2.aemeasurable]
  have e2 : ∀ o : Tr n, ∫⁻ t : V n, Φ o.1 t o.2 = ∫⁻ r : V n, Φ o.1 (r + α • o.1) o.2 := fun o =>
    (lintegral_add_right_eq_self (fun t => Φ o.1 t o.2) (α • o.1)).symm
  simp only [e2]
  have m3 : Measurable fun q : Tr n × V n => Φ q.1.1 (q.2 + α • q.1.1) q.1.2 :=
    hΦ (by fun_prop) (by fun_prop) (by fun_prop)
  rw [lintegral_lintegral_swap (f := fun (o : Tr n) (r : V n) => Φ o.1 (r + α • o.1) o.2)
    m3.aemeasurable]
  have e3 : ∀ r : V n, ∫⁻ o : Tr n, Φ o.1 (r + α • o.1) o.2 = ENNReal.ofReal (gd u (r - 0)) := by
    intro r
    have k := (S.tw l α r).lintegral_up f hf cf hv
    have k2 : ∀ o : Tr n, Φ o.1 (r + α • o.1) o.2 = ENNReal.ofReal (gd u (r - 0)) *
        ENNReal.ofReal (gd v (o.1 - f o.2) * (S.tw l α r).G o.1 o.2) := fun o => by
      rw [← ENNReal.ofReal_mul (gd_nonneg hu _)]
      simp only [Φ, add_sub_cancel_right, sub_zero]
      congr 1
      change _ = gd u r * (gd v (o.1 - f o.2) * S.G (o.1 - l • (r + α • o.1)) o.2)
      ring
    simp only [k2]
    have hm : Measurable fun o : Tr n =>
        ENNReal.ofReal (gd v (o.1 - f o.2) * (S.tw l α r).G o.1 o.2) := by
      have := (S.tw l α r).measurable_G; fun_prop
    rw [lintegral_const_mul _ hm, k, mul_one]
  simp only [e3]
  exact lintegral_gd_shift hu 0

/-- The probe-shifted relay output. -/
noncomputable def Wl (S : Sys ι κ n) (γ β l : ℝ) (ω : Om ι κ n) : V n :=
  ω.2.1.1 + l • (S.aA γ β ω.1 ω.2.1.2 + ω.2.2.1)

/-! ### Energies of the two residuals -/

lemma Wl_res (S : Sys ι κ n) (γ β l : ℝ) (ω : Om ι κ n) :
    S.Wl γ β l ω - (1 + l * √γ) • S.xA ω.1.1 ω.2.1.2 =
      (0 : ℝ) • S.xA ω.1.1 ω.2.1.2 + (1 - β * (l * √γ)) • S.xB ω.1.2 ω.2.1.2 + (1 : ℝ) • S.Z ω +
        l • ω.2.2.1 := by
  funext i
  simp only [Wl, aA, Z, Sys.s, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma T_res (S : Sys ι κ n) (γ β l α : ℝ) (ω : Om ι κ n) :
    S.aA γ β ω.1 ω.2.1.2 + ω.2.2.1 - α • S.Wl γ β l ω =
      (√γ - α * (1 + l * √γ)) • S.xA ω.1.1 ω.2.1.2 + (-β * √γ - α * (1 - β * (l * √γ))) •
        S.xB ω.1.2 ω.2.1.2 + (-α) • S.Z ω + (1 - α * l) • ω.2.2.1 := by
  funext i
  simp only [Wl, aA, Z, Sys.s, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma energy_lin (S : Sys ι κ n) {s : ℝ} (h : S.Pow s) (p q a b : ℝ) :
    Integrable (fun ω : Om ι κ n => nsq (p • S.xA ω.1.1 ω.2.1.2 + q • S.xB ω.1.2 ω.2.1.2 +
      a • S.Z ω + b • ω.2.2.1)) S.P ∧
    ∫ ω : Om ι κ n, nsq (p • S.xA ω.1.1 ω.2.1.2 + q • S.xB ω.1.2 ω.2.1.2 +
      a • S.Z ω + b • ω.2.2.1) ∂S.P =
      ∫ ω : Om ι κ n, nsq (p • S.xA ω.1.1 ω.2.1.2 + q • S.xB ω.1.2 ω.2.1.2) ∂S.P +
        (a ^ 2 + b ^ 2) * n :=
  S.energy_signal (X := fun m d => p • S.xA m.1 d + q • S.xB m.2 d) (S.measurable_lin p q)
    (S.causalD_lin p q) (h.lin p q).1 a b

lemma Wl_energy (S : Sys ι κ n) {s γ β l σ : ℝ} (h : S.Pow s)
    (hσ : (1 - β * (l * √γ)) ^ 2 * s + (1 + l ^ 2) ≤ σ) :
    Integrable (fun ω : Om ι κ n => nsq (S.Wl γ β l ω - (1 + l * √γ) • S.xA ω.1.1 ω.2.1.2)) S.P ∧
    ∫ ω : Om ι κ n, nsq (S.Wl γ β l ω - (1 + l * √γ) • S.xA ω.1.1 ω.2.1.2) ∂S.P ≤ n * σ := by
  simp only [Wl_res]
  obtain ⟨i, e⟩ := S.energy_lin h 0 (1 - β * (l * √γ)) 1 l
  refine ⟨i, ?_⟩
  rw [e]
  have h1 := (h.lin 0 (1 - β * (l * √γ))).2
  have h2 := mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  nlinarith

lemma T_energy (S : Sys ι κ n) {s k γ β l α u : ℝ} (h : S.Pow s) (hr : |S.rho| ≤ n * k)
    (hu : (1 - α * l) ^ 2 + α ^ 2 + ((√γ - α * (1 + l * √γ)) ^ 2 +
      (-β * √γ - α * (1 - β * (l * √γ))) ^ 2) * s +
      2 * |(√γ - α * (1 + l * √γ)) * (-β * √γ - α * (1 - β * (l * √γ)))| * k ≤ u) :
    Integrable (fun ω : Om ι κ n => nsq (S.aA γ β ω.1 ω.2.1.2 + ω.2.2.1 - α • S.Wl γ β l ω)) S.P ∧
    ∫ ω : Om ι κ n, nsq (S.aA γ β ω.1 ω.2.1.2 + ω.2.2.1 - α • S.Wl γ β l ω) ∂S.P ≤ n * u := by
  simp only [T_res]
  generalize √γ - α * (1 + l * √γ) = p at *
  generalize -β * √γ - α * (1 - β * (l * √γ)) = q at *
  obtain ⟨i, e⟩ := S.energy_lin h p q (-α) (1 - α * l)
  refine ⟨i, ?_⟩
  rw [e]
  have h1 := (h.lin p q).2
  have h2 := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h3 : p * q * S.rho ≤ |p * q| * (n * k) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr (abs_nonneg _))
  nlinarith

/-! ### Mixture over the first message -/

/-- Component of the output mixture. -/
noncomputable def TT (S : Sys ι κ n) (σ c : ℝ) (i : ι) (p : V n × (V n × V n)) : ℝ :=
  gd σ (p.1 - c • S.xA i p.2)

/-- Unnormalized output mixture over the first message. -/
noncomputable def SS (S : Sys ι κ n) (σ c : ℝ) (p : V n × (V n × V n)) : ℝ := ∑ i, S.TT σ c i p

lemma TT_pos (S : Sys ι κ n) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (i : ι) (p) : 0 < S.TT σ c i p :=
  gd_pos hσ _

lemma SS_pos (S : Sys ι κ n) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (p) : 0 < S.SS σ c p :=
  Finset.sum_pos (fun i _ => S.TT_pos hσ c i p) Finset.univ_nonempty

lemma measurable_TT (S : Sys ι κ n) (σ c : ℝ) (i : ι) : Measurable (S.TT σ c i) := by
  have h1 : Measurable fun p : V n × (V n × V n) => S.xA i p.2 := (S.mA i).comp measurable_snd
  have h2 : Measurable fun p : V n × (V n × V n) => p.1 - c • S.xA i p.2 :=
    measurable_fst.fun_sub (h1.fun_const_smul c)
  exact Measurable.comp (g := gd σ) (f := fun p : V n × (V n × V n) => p.1 - c • S.xA i p.2)
    (measurable_gd σ) h2

lemma measurable_SS (S : Sys ι κ n) (σ c : ℝ) : Measurable (S.SS σ c) := by
  have h := Finset.measurable_sum (f := fun i p => S.TT σ c i p) Finset.univ
    fun i _ => S.measurable_TT σ c i
  exact h

lemma TT_le_SS (S : Sys ι κ n) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (i : ι) (p) :
    S.TT σ c i p ≤ S.SS σ c p :=
  Finset.single_le_sum (f := fun i => S.TT σ c i p) (fun i _ => (S.TT_pos hσ c i p).le)
    (Finset.mem_univ i)

lemma SS_le (S : Sys ι κ n) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) (p) :
    S.SS σ c p ≤ Fintype.card ι * Real.exp (-lz n σ) := by
  calc S.SS σ c p ≤ ∑ _i : ι, Real.exp (-lz n σ) := Finset.sum_le_sum fun i _ => gd_le hσ _
    _ = _ := by simp

lemma measurable_Wl (S : Sys ι κ n) (γ β l : ℝ) : Measurable (S.Wl γ β l) := by
  have h1 : Measurable fun ω : Om ι κ n => S.aA γ β ω.1 ω.2.1.2 :=
    measurable_msg (S.measurable_aA γ β) (g := fun ω : Om ι κ n => ω.2.1.2) (by fun_prop)
  have h2 : Measurable fun ω : Om ι κ n => ω.2.1.1 := by fun_prop
  have h3 : Measurable fun ω : Om ι κ n => ω.2.2.1 := by fun_prop
  exact h2.fun_add ((h1.fun_add h3).fun_const_smul l)

/-- The arm and the terminals' outputs. -/
noncomputable def WD (S : Sys ι κ n) (γ β l : ℝ) (ω : Om ι κ n) : V n × (V n × V n) :=
  (S.Wl γ β l ω, ω.2.1.2)

lemma measurable_WD (S : Sys ι κ n) (γ β l : ℝ) : Measurable (S.WD γ β l) := by
  have h2 : Measurable fun ω : Om ι κ n => ω.2.1.2 := by fun_prop
  exact (S.measurable_Wl γ β l).prodMk h2

/-- The entropy of the first message given the arm, against the mixture. -/
lemma condEnt_arm (S : Sys ι κ n) {γ β l σ E : ℝ} (hσ : 0 < σ)
    (hi : Integrable (fun ω : Om ι κ n => nsq (S.Wl γ β l ω - (1 + l * √γ) • S.xA ω.1.1 ω.2.1.2)) S.P)
    (hE : ∫ ω : Om ι κ n, nsq (S.Wl γ β l ω - (1 + l * √γ) • S.xA ω.1.1 ω.2.1.2) ∂S.P ≤ E) :
    Integrable (fun ω : Om ι κ n => Real.log (S.SS σ (1 + l * √γ) (S.WD γ β l ω))) S.P ∧
    condEnt S.P (fun ω : Om ι κ n => ω.1.1) (S.WD γ β l) ≤ lz n σ + E / (2 * σ) +
      ∫ ω : Om ι κ n, Real.log (S.SS σ (1 + l * √γ) (S.WD γ β l ω)) ∂S.P := by
  set c := 1 + l * √γ
  have hU : Measurable fun ω : Om ι κ n => ω.1.1 := by fun_prop
  have hO := S.measurable_WD γ β l
  obtain ⟨j1, f1⟩ := S.log_gd_int hσ hi
  have j1' : Integrable (fun ω : Om ι κ n => Real.log (S.TT σ c ω.1.1 (S.WD γ β l ω))) S.P := j1
  have f1' : ∫ ω : Om ι κ n, Real.log (S.TT σ c ω.1.1 (S.WD γ β l ω)) ∂S.P = -lz n σ -
    (∫ ω : Om ι κ n, nsq (S.Wl γ β l ω - c • S.xA ω.1.1 ω.2.1.2) ∂S.P) / (2 * σ) := f1
  have hSm : Measurable fun ω : Om ι κ n => S.SS σ c (S.WD γ β l ω) := (S.measurable_SS σ c).comp hO
  have iS : Integrable (fun ω : Om ι κ n => Real.log (S.SS σ c (S.WD γ β l ω))) S.P :=
    integrable_of_between hSm.log.aestronglyMeasurable j1'
      (integrable_const (Real.log (Fintype.card ι * Real.exp (-lz n σ))))
      (ae_of_all _ fun ω => Real.log_le_log (S.TT_pos hσ c _ _) (S.TT_le_SS hσ c _ _))
      (ae_of_all _ fun ω => Real.log_le_log (S.SS_pos hσ c _) (S.SS_le hσ c _))
  have hl : ∀ ω : Om ι κ n, Real.log (S.TT σ c ω.1.1 (S.WD γ β l ω) / S.SS σ c (S.WD γ β l ω)) =
      Real.log (S.TT σ c ω.1.1 (S.WD γ β l ω)) - Real.log (S.SS σ c (S.WD γ β l ω)) := fun ω =>
    Real.log_div (S.TT_pos hσ c _ _).ne' (S.SS_pos hσ c _).ne'
  have hA := condEnt_le_of_test (μ := S.P) hU hO (F := fun i p => S.TT σ c i p / S.SS σ c p)
    (fun i => (S.measurable_TT σ c i).fun_div (S.measurable_SS σ c))
    (fun i p => (div_pos (S.TT_pos hσ c i p) (S.SS_pos hσ c p)).le)
    (fun p => by rw [← Finset.sum_div]; exact (div_self (S.SS_pos hσ c p).ne').le)
    (ae_of_all _ fun ω => div_pos (S.TT_pos hσ c _ _) (S.SS_pos hσ c _)) (by
      simp only [hl]; exact j1'.fun_sub iS)
  simp only [hl] at hA
  rw [integral_sub j1' iS, f1'] at hA
  refine ⟨iS, ?_⟩
  have : (∫ ω : Om ι κ n, nsq (S.Wl γ β l ω - c • S.xA ω.1.1 ω.2.1.2) ∂S.P) / (2 * σ) ≤
    E / (2 * σ) := by gcongr
  linarith

/-! ### The test density for the transcript and the probe -/

/-- Test density. -/
noncomputable def qt (S : Sys ι κ n) (σ c u l α : ℝ) (p : Tr n × V n) : ℝ :=
  S.SS σ c (p.1.1 + l • p.2, p.1.2) * gd u (p.2 - α • (p.1.1 + l • p.2)) * S.G p.1.1 p.1.2

lemma qt_pos (S : Sys ι κ n) {σ u : ℝ} (hσ : 0 < σ) (hu : 0 < u) (c l α : ℝ) (p) :
    0 < S.qt σ c u l α p :=
  mul_pos (mul_pos (S.SS_pos hσ c _) (gd_pos hu _)) (S.G_pos _ _)

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype κ]
  [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_gdT (u l α : ℝ) :
    Measurable fun p : Tr n × V n => gd u (p.2 - α • (p.1.1 + l • p.2)) := by
  have h : Measurable fun p : Tr n × V n => p.2 - α • (p.1.1 + l • p.2) := by fun_prop
  exact Measurable.comp (g := gd u) (f := fun p : Tr n × V n => p.2 - α • (p.1.1 + l • p.2))
    (measurable_gd u) h

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype κ]
  [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_Gp (S : Sys ι κ n) : Measurable fun p : Tr n × V n => S.G p.1.1 p.1.2 :=
  Measurable.comp (g := fun o : V n × V n × V n => S.G o.1 o.2) (f := fun p : Tr n × V n => p.1)
    S.measurable_G measurable_fst

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype κ]
  [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma measurable_shp (l : ℝ) :
    Measurable fun p : Tr n × V n => ((p.1.1 + l • p.2, p.1.2) : V n × (V n × V n)) := by fun_prop

lemma measurable_qt (S : Sys ι κ n) (σ c u l α : ℝ) : Measurable (S.qt σ c u l α) := by
  have h1 : Measurable fun p : Tr n × V n => S.SS σ c (p.1.1 + l • p.2, p.1.2) :=
    Measurable.comp (g := S.SS σ c)
      (f := fun p : Tr n × V n => ((p.1.1 + l • p.2, p.1.2) : V n × (V n × V n)))
      (S.measurable_SS σ c) (measurable_shp l)
  exact (h1.fun_mul (measurable_gdT u l α)).fun_mul S.measurable_Gp

lemma lintegral_qt (S : Sys ι κ n) {σ u : ℝ} (hσ : 0 < σ) (hu : 0 < u) (c l α : ℝ) :
    ∫⁻ p, ENNReal.ofReal (S.qt σ c u l α p) ∂((volume : Measure (Tr n)).prod volume) =
      ENNReal.ofReal (Fintype.card ι) := by
  have e : ∀ p : Tr n × V n, ENNReal.ofReal (S.qt σ c u l α p) =
      ∑ i, ENNReal.ofReal (gd σ (p.1.1 + l • p.2 - c • S.xA i p.1.2) *
        gd u (p.2 - α • (p.1.1 + l • p.2)) * S.G p.1.1 p.1.2) := by
    intro p
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (mul_pos (mul_pos (gd_pos hσ _)
      (gd_pos hu _)) (S.G_pos _ _)).le]
    simp only [qt, SS, TT, Finset.sum_mul]
  have hm : ∀ i, Measurable fun p : Tr n × V n => ENNReal.ofReal (gd σ (p.1.1 + l • p.2 -
      c • S.xA i p.1.2) * gd u (p.2 - α • (p.1.1 + l • p.2)) * S.G p.1.1 p.1.2) := fun i => by
    have h1 : Measurable fun p : Tr n × V n => S.TT σ c i (p.1.1 + l • p.2, p.1.2) :=
      Measurable.comp (g := S.TT σ c i)
        (f := fun p : Tr n × V n => ((p.1.1 + l • p.2, p.1.2) : V n × (V n × V n)))
        (S.measurable_TT σ c i) (measurable_shp l)
    exact ((h1.fun_mul (measurable_gdT u l α)).fun_mul S.measurable_Gp).ennreal_ofReal
  simp only [e]
  rw [lintegral_finsetSum _ fun i _ => hm i]
  have e2 : ∀ i, ∫⁻ p : Tr n × V n, ENNReal.ofReal (gd σ (p.1.1 + l • p.2 -
      c • S.xA i p.1.2) * gd u (p.2 - α • (p.1.1 + l • p.2)) * S.G p.1.1 p.1.2)
      ∂((volume : Measure (Tr n)).prod volume) = 1 := fun i =>
    S.lintegral_test l α hσ hu (f := fun d => c • S.xA i d) ((S.mA i).fun_const_smul c)
      fun j d d' hd => by simp only [Pi.smul_apply, S.cA i j d d' hd]
  simp only [e2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ENNReal.ofReal_natCast]

/-- Likelihood of the first probe. -/
noncomputable def gm (S : Sys ι κ n) (γ β : ℝ) (m : ι × κ) (o : Tr n) (t : V n) : ℝ :=
  gd 1 (t - S.aA γ β m o.2)

lemma measurable_gm (S : Sys ι κ n) (γ β : ℝ) (m : ι × κ) :
    Measurable fun p : Tr n × V n => S.gm γ β m p.1 p.2 := by
  have h0 : Measurable fun p : Tr n × V n => p.1.2 := by fun_prop
  have h1 : Measurable fun p : Tr n × V n => S.aA γ β m p.1.2 := (S.measurable_aA γ β m).comp h0
  exact Measurable.comp (g := gd 1) (f := fun p : Tr n × V n => p.2 - S.aA γ β m p.1.2)
    (measurable_gd 1) (measurable_snd.fun_sub h1)

/-- Likelihood ratio times posterior. -/
noncomputable def XX (S : Sys ι κ n) (γ β σ c u l α : ℝ) (m : ι × κ) (p : Tr n × V n) : ℝ :=
  S.r1 (S.aA γ β) m p *
    (Fintype.card κ * (S.qt σ c u l α p / (S.F m p.1 * S.gm γ β m p.1 p.2)))

lemma XX_int (S : Sys ι κ n) {σ u : ℝ} (hσ : 0 < σ) (hu : 0 < u) (γ β c l α : ℝ) :
    (∀ m, Measurable (S.XX γ β σ c u l α m)) ∧ (∀ m p, 0 < S.XX γ β σ c u l α m p) ∧
    ∫⁻ ω : Om ι κ n, ENNReal.ofReal
      (S.XX γ β σ c u l α ω.1 (O1 (S.aA γ β) Prod.fst ω)) ∂S.P ≤ 1 := by
  have ha := S.measurable_aA γ β
  have hp1 : MeasurePreserving (Prod.fst : V n × V n → V n) (gg n) (gam n 1) :=
    measurePreserving_fst
  have hR := S.isPost_O1 ha hp1
  have hNB : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (ι × κ) : ℝ) = Fintype.card ι * Fintype.card κ := by
    rw [Fintype.card_prod, Nat.cast_mul]
  have hqm := S.measurable_qt σ c u l α
  have hqp := S.qt_pos hσ hu c l α
  have hgp : ∀ m o t, 0 < S.gm γ β m o t := fun m o t => gd_pos one_pos _
  have hgm := S.measurable_gm γ β
  have hFm : ∀ m, Measurable fun p : Tr n × V n => S.F m p.1 := fun m =>
    (S.measurable_F m).comp measurable_fst
  have hcp : ∀ m (p : Tr n × V n), 0 < (Fintype.card κ : ℝ) *
      (S.qt σ c u l α p / (S.F m p.1 * S.gm γ β m p.1 p.2)) := fun m p =>
    mul_pos hNB (div_pos (hqp p) (mul_pos (S.F_pos _ _) (hgp _ _ _)))
  have hRp : ∀ m p, 0 < S.r1 (S.aA γ β) m p := fun m p => (S.wts_pH _).rw_pos _ _
  have hXm : ∀ m, Measurable (S.XX γ β σ c u l α m) := fun m => by
    have h1 := (hqm.fun_div ((hFm m).fun_mul (hgm m))).const_mul (Fintype.card κ : ℝ)
    exact (hR.meas m).fun_mul h1
  refine ⟨hXm, fun m p => mul_pos (hRp m p) (hcp m p), ?_⟩
  have hB : ∀ m, Measurable fun p : Tr n × (V n × V n) => S.aA γ β m p.1.2 + p.2.1 := fun m => by
    have h0 : Measurable fun p : Tr n × (V n × V n) => p.1.2 := by fun_prop
    have h1 : Measurable fun p : Tr n × (V n × V n) => p.2.1 := by fun_prop
    exact ((ha m).comp h0).fun_add h1
  have hl := S.lintegral_probe (T := V n) (τ := volume) (g := S.gm γ β)
    (B := fun m o w => S.aA γ β m o.2 + w.1) hgm hB (fun m o h hh => by
      have h2 : Measurable fun z => h (S.aA γ β m o.2 + z) := by fun_prop
      rw [hp1.lintegral_comp h2, lintegral_gam_shift one_pos hh]; rfl)
    (h := fun m p => ENNReal.ofReal (S.XX γ β σ c u l α m p)) (fun m => (hXm m).ennreal_ofReal)
  refine le_of_eq (hl.trans ?_)
  have hj : ∀ m, Measurable fun p : Tr n × V n =>
      ENNReal.ofReal (S.r1 (S.aA γ β) m p) * ENNReal.ofReal (S.qt σ c u l α p) :=
    fun m => (hR.meas m).ennreal_ofReal.fun_mul hqm.ennreal_ofReal
  have e : ∀ m, ∫⁻ p : Tr n × V n, ENNReal.ofReal (S.XX γ β σ c u l α m p) *
      ENNReal.ofReal (S.F m p.1 * S.gm γ β m p.1 p.2) ∂((volume : Measure (Tr n)).prod volume) =
      ENNReal.ofReal (Fintype.card κ) * ∫⁻ p : Tr n × V n, ENNReal.ofReal (S.r1 (S.aA γ β) m p) *
        ENNReal.ofReal (S.qt σ c u l α p) ∂((volume : Measure (Tr n)).prod volume) := by
    intro m
    rw [← lintegral_const_mul _ (hj m)]
    refine lintegral_congr fun p => ?_
    have hFg := mul_pos (S.F_pos m p.1) (hgp m p.1 p.2)
    unfold XX
    rw [← ENNReal.ofReal_mul (mul_pos (hRp m p) (hcp m p)).le, ← ENNReal.ofReal_mul (hRp m p).le,
      ← ENNReal.ofReal_mul hNB.le]
    refine congrArg ENNReal.ofReal ?_
    generalize S.r1 (S.aA γ β) m p = r0
    generalize S.qt σ c u l α p = q0
    generalize S.F m p.1 * S.gm γ β m p.1 p.2 = g0 at hFg ⊢
    have := hFg.ne'
    field_simp
  simp only [e]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← lintegral_finsetSum _ fun m _ => hj m]
  have e2 : ∀ p, ∑ m, ENNReal.ofReal (S.r1 (S.aA γ β) m p) * ENNReal.ofReal (S.qt σ c u l α p) =
      ENNReal.ofReal (S.qt σ c u l α p) := fun p => by
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun m _ => (hRp m p).le, hR.sum_one,
      ENNReal.ofReal_one, one_mul]
  simp only [e2]
  rw [S.lintegral_qt hσ hu, ← ENNReal.ofReal_mul hNB.le, mul_comm (Fintype.card κ : ℝ), ← hcard]
  exact wt_mul _ rfl

lemma log_XX (S : Sys ι κ n) {σ u : ℝ} (hσ : 0 < σ) (hu : 0 < u) (γ β l α : ℝ) (c : ℝ)
    (ω : Om ι κ n) :
    Real.log (S.XX γ β σ c u l α ω.1 (O1 (S.aA γ β) Prod.fst ω)) =
      (Real.log (S.r1 (S.aA γ β) ω.1 (O1 (S.aA γ β) Prod.fst ω)) + Real.log (Fintype.card κ)) +
      ((Real.log (S.SS σ c (S.WD γ β l ω)) +
        Real.log (gd u (S.aA γ β ω.1 ω.2.1.2 + ω.2.2.1 - α • S.Wl γ β l ω))) -
      (Real.log (gd 1 (S.Z ω)) + Real.log (gd 1 ω.2.2.1))) := by
  have hNB : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  set O := O1 (S.aA γ β) Prod.fst ω with hO
  have hRp : 0 < S.r1 (S.aA γ β) ω.1 O := (S.wts_pH _).rw_pos _ _
  have hqp := S.qt_pos hσ hu c l α O
  have hgp : 0 < S.gm γ β ω.1 O.1 O.2 := gd_pos one_pos _
  have hFp := S.F_pos ω.1 O.1
  have hFg := mul_pos hFp hgp
  have q1 : Real.log (S.qt σ c u l α O) = Real.log (S.SS σ c (S.WD γ β l ω)) +
      Real.log (gd u (S.aA γ β ω.1 ω.2.1.2 + ω.2.2.1 - α • S.Wl γ β l ω)) +
      Real.log (S.G ω.2.1.1 ω.2.1.2) := by
    have e : S.qt σ c u l α O = S.SS σ c (S.WD γ β l ω) *
      gd u (S.aA γ β ω.1 ω.2.1.2 + ω.2.2.1 - α • S.Wl γ β l ω) * S.G ω.2.1.1 ω.2.1.2 := rfl
    rw [e, Real.log_mul (mul_pos (S.SS_pos hσ c _) (gd_pos hu _)).ne' (S.G_pos _ _).ne',
      Real.log_mul (S.SS_pos hσ c _).ne' (gd_pos hu _).ne']
  have q2 : Real.log (S.F ω.1 O.1) = Real.log (gd 1 (S.Z ω)) + Real.log (S.G ω.2.1.1 ω.2.1.2) := by
    have e : S.F ω.1 O.1 = gd 1 (S.Z ω) * S.G ω.2.1.1 ω.2.1.2 := rfl
    rw [e, Real.log_mul (gd_pos one_pos _).ne' (S.G_pos _ _).ne']
  have q3 : S.gm γ β ω.1 O.1 O.2 = gd 1 ω.2.2.1 := by
    have e : S.gm γ β ω.1 O.1 O.2 = gd 1 (S.aA γ β ω.1 ω.2.1.2 + ω.2.2.1 - S.aA γ β ω.1 ω.2.1.2) :=
      rfl
    rw [e, add_sub_cancel_left]
  unfold XX
  rw [Real.log_mul hRp.ne' (mul_pos hNB (div_pos hqp hFg)).ne', Real.log_mul hNB.ne'
    (div_pos hqp hFg).ne', Real.log_div hqp.ne' hFg.ne', Real.log_mul hFp.ne' hgp.ne', q1, q2, q3]
  ring

/-- The entropy of the messages given the transcript and the probe is large. -/
lemma condEnt_probe_ge (S : Sys ι κ n) {γ β l α σ u E c : ℝ} (hσ : 0 < σ) (hu : 0 < u)
    (hi : Integrable (fun ω : Om ι κ n =>
      nsq (S.aA γ β ω.1 ω.2.1.2 + ω.2.2.1 - α • S.Wl γ β l ω)) S.P)
    (hE : ∫ ω : Om ι κ n, nsq (S.aA γ β ω.1 ω.2.1.2 + ω.2.2.1 - α • S.Wl γ β l ω) ∂S.P ≤ E)
    (iS : Integrable (fun ω : Om ι κ n => Real.log (S.SS σ c (S.WD γ β l ω))) S.P) :
    Real.log (Fintype.card κ) + ∫ ω : Om ι κ n, Real.log (S.SS σ c (S.WD γ β l ω)) ∂S.P -
      lz n u - E / (2 * u) + 2 * lz n 1 + n ≤
      condEnt S.P (fun ω : Om ι κ n => ω.1) (O1 (S.aA γ β) Prod.fst) := by
  have ha := S.measurable_aA γ β
  have hp1 : MeasurePreserving (Prod.fst : V n × V n → V n) (gg n) (gam n 1) :=
    measurePreserving_fst
  have hU : Measurable fun ω : Om ι κ n => ω.1 := by fun_prop
  have hO := measurable_O1 (ι := ι) (κ := κ) ha hp1.measurable
  have hR := S.isPost_O1 ha hp1
  obtain ⟨iZ, eZ⟩ := S.energy_Z
  obtain ⟨iN, eN⟩ := S.energy_N
  obtain ⟨j2, f2⟩ := S.log_gd_int hu hi
  obtain ⟨j3, f3⟩ := S.log_gd_int one_pos iZ
  obtain ⟨j4, f4⟩ := S.log_gd_int one_pos iN
  obtain ⟨hXm, hXp, hXi⟩ := S.XX_int hσ hu γ β c l α
  have key := integral_log_nonpos (μ := S.P)
    (measurable_eval_finite hXm hU hO).aestronglyMeasurable (ae_of_all _ fun ω => hXp _ _) hXi
  have i5 := hR.integrable_log hU hO
  have ic : Integrable (fun _ : Om ι κ n => Real.log (Fintype.card κ)) S.P := integrable_const _
  simp only [S.log_XX hσ hu] at key
  rw [integral_add (i5.fun_add ic) ((iS.fun_add j2).fun_sub (j3.fun_add j4)),
    integral_add i5 ic, integral_sub (iS.fun_add j2) (j3.fun_add j4),
    integral_add iS j2, integral_add j3 j4, f2, f3, f4, eZ, eN] at key
  simp only [integral_const, probReal_univ, one_smul] at key
  have h5 := hR.condEnt_eq hU hO
  rw [h5]
  have : (∫ ω : Om ι κ n, nsq (S.aA γ β ω.1 ω.2.1.2 + ω.2.2.1 - α • S.Wl γ β l ω) ∂S.P) / (2 * u) ≤
    E / (2 * u) := by gcongr
  linarith

/-- **One arm.** -/
theorem arm (S : Sys ι κ n) {s k γ β l α σ u : ℝ} (h : S.Pow s) (hr : |S.rho| ≤ n * k)
    (hσ0 : 0 < σ) (hu0 : 0 < u)
    (hσ : (1 - β * (l * √γ)) ^ 2 * s + (1 + l ^ 2) ≤ σ)
    (hu : (1 - α * l) ^ 2 + α ^ 2 + ((√γ - α * (1 + l * √γ)) ^ 2 +
      (-β * √γ - α * (1 - β * (l * √γ))) ^ 2) * s +
      2 * |(√γ - α * (1 + l * √γ)) * (-β * √γ - α * (1 - β * (l * √γ)))| * k ≤ u) :
    condEnt S.P (fun ω : Om ι κ n => ω.1) (fun ω => (S.Wl γ β l ω, ω.2.1.2)) -
      condEnt S.P (fun ω : Om ι κ n => ω.1) (O1 (S.aA γ β) Prod.fst) ≤
      -S.IB + n / 2 * Real.log σ + n / 2 * Real.log u := by
  have hUA : Measurable fun ω : Om ι κ n => ω.1.1 := by fun_prop
  have hUB : Measurable fun ω : Om ι κ n => ω.1.2 := by fun_prop
  have hWD := S.measurable_WD γ β l
  obtain ⟨iR1, bR1⟩ := S.Wl_energy h hσ
  obtain ⟨iR2, bR2⟩ := S.T_energy (l := l) h hr hu
  obtain ⟨iS, hA⟩ := S.condEnt_arm hσ0 iR1 bR1
  have hB := S.condEnt_probe_ge hσ0 hu0 iR2 bR2 iS
  -- chain rule for the pair and data processing
  have c1 := condEnt_prod (μ := S.P) hUA hUB hWD
  have hf : Measurable fun p : ι × (V n × (V n × V n)) => (p.1, p.2.2.1) := by fun_prop
  have c2 := condEnt_le_comp (μ := S.P) hUB (hUA.prodMk hWD) hf
  have c3 : S.IB = Real.log (Fintype.card κ) -
    condEnt S.P (fun ω : Om ι κ n => ω.1.2) (fun ω => (ω.1.1, ω.2.1.2.1)) := rfl
  have c1' : condEnt S.P (fun ω : Om ι κ n => ω.1) (fun ω => (S.Wl γ β l ω, ω.2.1.2)) =
    condEnt S.P (fun ω : Om ι κ n => ω.1.1) (S.WD γ β l) +
      condEnt S.P (fun ω : Om ι κ n => ω.1.2) (fun ω => (ω.1.1, S.WD γ β l ω)) := c1
  have c2' : condEnt S.P (fun ω : Om ι κ n => ω.1.2) (fun ω => (ω.1.1, S.WD γ β l ω)) ≤
    condEnt S.P (fun ω : Om ι κ n => ω.1.2) (fun ω => (ω.1.1, ω.2.1.2.1)) := c2
  have g1 : (n : ℝ) * σ / (2 * σ) = n / 2 := by field_simp
  have g2' : (n : ℝ) * u / (2 * u) = n / 2 := by field_simp
  rw [g1] at hA
  rw [g2'] at hB
  have l1 := lz_sub n hσ0
  have l2 := lz_sub n hu0
  rw [c1']
  linarith

end Sys

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
