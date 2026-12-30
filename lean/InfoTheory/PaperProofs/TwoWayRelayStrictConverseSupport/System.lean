import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Network

/-! The probability space of a code: messages, transcript and probe noises. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

/-! ### Uniform messages -/

section Unif

variable (ι : Type*) [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- The uniform law on a finite set. -/
noncomputable def unif : Measure ι := (Fintype.card ι : ℝ≥0∞)⁻¹ • Measure.count

variable {ι}

lemma lintegral_unif (h : ι → ℝ≥0∞) :
    ∫⁻ m, h m ∂(unif ι) = ∑ m, (Fintype.card ι : ℝ≥0∞)⁻¹ * h m := by
  unfold unif
  rw [lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul, Finset.mul_sum]

instance : IsProbabilityMeasure (unif ι) := ⟨by
  have h := lintegral_unif (ι := ι) (fun _ => 1)
  rw [lintegral_one] at h
  rw [h]
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)⟩

end Unif

/-! ### Systems -/

/-- Agreement of two downlink blocks strictly before time `i`. -/
def AgreeD {n : ℕ} (i : Fin n) (d d' : V n × V n) : Prop :=
  ∀ t < i, d.1 t = d'.1 t ∧ d.2 t = d'.2 t

/-- The data of a code that the converse uses: channel inputs of the two terminals as functions of
the own message and the downlink outputs, and the relay input as a function of the relay output. -/
structure Sys (ι κ : Type*) (n : ℕ) where
  xA : ι → V n × V n → V n
  xB : κ → V n × V n → V n
  xR : V n → V n
  mA : ∀ a, Measurable (xA a)
  mB : ∀ b, Measurable (xB b)
  mR : Measurable xR
  cA : ∀ a i d d', AgreeD i d d' → xA a d i = xA a d' i
  cB : ∀ b i d d', AgreeD i d d' → xB b d i = xB b d' i
  cR : ∀ i (y y' : V n), (∀ t < i, y t = y' t) → xR y i = xR y' i

variable {ι κ : Type*} {n : ℕ}

namespace Sys

/-- Exchange of the two terminals (messages, inputs and downlink outputs). -/
def swap (S : Sys ι κ n) : Sys κ ι n where
  xA b d := S.xB b d.swap
  xB a d := S.xA a d.swap
  xR := S.xR
  mA b := (S.mB b).comp measurable_swap
  mB a := (S.mA a).comp measurable_swap
  mR := S.mR
  cA b i d d' h := S.cB b i _ _ fun t ht => (h t ht).symm
  cB a i d d' h := S.cA a i _ _ fun t ht => (h t ht).symm
  cR := S.cR

/-- Sum of the two uplink inputs. -/
def s (S : Sys ι κ n) (m : ι × κ) (d : V n × V n) : V n := S.xA m.1 d + S.xB m.2 d

lemma measurable_s (S : Sys ι κ n) (m : ι × κ) : Measurable (S.s m) :=
  (S.mA m.1).add (S.mB m.2)

/-- A network with uplink mean `f(d)` and downlink means `x_R(y)`. -/
def upDrift (S : Sys ι κ n) (f : V n × V n → V n) (hf : Measurable f)
    (cf : ∀ i d d', AgreeD i d d' → f d i = f d' i) : Drift n where
  R o := f o.2
  A o := S.xR o.1
  B o := S.xR o.1
  mR := hf.comp measurable_snd
  mA := S.mR.comp measurable_fst
  mB := S.mR.comp measurable_fst
  cR i o o' h := cf i _ _ fun t ht => (h t ht).2
  cA i o o' h := S.cR i _ _ fun t ht => (h t ht).1
  cB i o o' h := S.cR i _ _ fun t ht => (h t ht).1

/-- The network of the code for the message pair `m`. -/
def drift (S : Sys ι κ n) (m : ι × κ) : Drift n :=
  S.upDrift (S.s m) (S.measurable_s m) fun i d d' h => by
    simp only [s, Pi.add_apply, S.cA m.1 i d d' h, S.cB m.2 i d d' h]

/-- Downlink likelihood. -/
noncomputable def G (S : Sys ι κ n) (y : V n) (d : V n × V n) : ℝ :=
  gd 1 (d.1 - S.xR y) * gd 1 (d.2 - S.xR y)

/-- Density of the transcript given the messages. -/
noncomputable def F (S : Sys ι κ n) (m : ι × κ) (o : Tr n) : ℝ :=
  gd 1 (o.1 - S.s m o.2) * S.G o.1 o.2

lemma dens_drift (S : Sys ι κ n) (m : ι × κ) (o : Tr n) : (S.drift m).dens 1 1 1 o = S.F m o := by
  simp only [Drift.dens, drift, upDrift, F, G, mul_assoc]

lemma dens_upDrift (S : Sys ι κ n) (f hf cf) (v : ℝ) (o : Tr n) :
    (S.upDrift f hf cf).dens v 1 1 o = gd v (o.1 - f o.2) * S.G o.1 o.2 := by
  simp only [Drift.dens, upDrift, G, mul_assoc]

lemma G_pos (S : Sys ι κ n) (y d) : 0 < S.G y d := mul_pos (gd_pos one_pos _) (gd_pos one_pos _)
lemma F_pos (S : Sys ι κ n) (m o) : 0 < S.F m o := mul_pos (gd_pos one_pos _) (S.G_pos _ _)

@[fun_prop] lemma measurable_G (S : Sys ι κ n) : Measurable fun p : V n × V n × V n => S.G p.1 p.2 := by
  have := S.mR; unfold G; fun_prop

@[fun_prop] lemma measurable_F (S : Sys ι κ n) (m) : Measurable (S.F m) := by
  have := S.measurable_s m; have := S.measurable_G; unfold F; fun_prop

lemma lintegral_up (S : Sys ι κ n) (f : V n × V n → V n) (hf : Measurable f)
    (cf : ∀ i d d', AgreeD i d d' → f d i = f d' i) {v : ℝ} (hv : 0 < v) :
    ∫⁻ o : Tr n, ENNReal.ofReal (gd v (o.1 - f o.2) * S.G o.1 o.2) = 1 := by
  rw [← (S.upDrift f hf cf).lintegral_dens hv one_pos one_pos]
  simp only [dens_upDrift]

variable [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

/-- Sample space: messages, transcript (or channel noises), probe noises. -/
abbrev Om (ι κ : Type*) (n : ℕ) := (ι × κ) × Tr n × (V n × V n)

/-- The law of messages, channel noises and probe noises. -/
noncomputable def base (ι κ : Type*) (n : ℕ) [Fintype ι] [Fintype κ]
    [MeasurableSpace ι] [MeasurableSpace κ] : Measure (Om ι κ n) :=
  (unif (ι × κ)).prod ((Drift.noise n 1 1 1).prod ((gam n 1).prod (gam n 1)))

instance : IsProbabilityMeasure (base ι κ n) := by unfold base; infer_instance

/-- From noises to outputs. -/
noncomputable def out (S : Sys ι κ n) (ω : Om ι κ n) : Om ι κ n :=
  (ω.1, (S.drift ω.1).net ω.2.1, ω.2.2)

omit [Nonempty ι] [Nonempty κ] in
@[fun_prop] lemma measurable_out (S : Sys ι κ n) : Measurable S.out := by
  have h : Measurable fun p : (ι × κ) × Tr n => (S.drift p.1).net p.2 :=
    measurable_from_prod_countable_right fun m => (S.drift m).net.measurable
  exact measurable_fst.prodMk
    ((h.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))

/-- The joint law of messages, transcript and probe noises. -/
noncomputable def P (S : Sys ι κ n) : Measure (Om ι κ n) := (base ι κ n).map S.out

instance (S : Sys ι κ n) : IsProbabilityMeasure S.P := ⟨by
  unfold P; rw [Measure.map_apply S.measurable_out MeasurableSet.univ]; simp⟩

/-- Weight of one message pair. -/
noncomputable def wt (ι κ : Type*) [Fintype ι] [Fintype κ] : ℝ≥0∞ :=
  (Fintype.card (ι × κ) : ℝ≥0∞)⁻¹

omit [MeasurableSpace ι] [MeasurableSpace κ] [DiscreteMeasurableSpace ι]
  [DiscreteMeasurableSpace κ] in
lemma sum_wt : ∑ _m : ι × κ, wt ι κ = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, wt]
  exact ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _)

/-- **Expectation formula.** -/
theorem lintegral_P (S : Sys ι κ n) {h : Om ι κ n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, h ω ∂S.P = ∑ m, wt ι κ * ∫⁻ w, (∫⁻ o : Tr n, h (m, o, w) * ENNReal.ofReal (S.F m o))
      ∂((gam n 1).prod (gam n 1)) := by
  have hh2 : Measurable fun ω => h (S.out ω) := hh.comp S.measurable_out
  unfold P base
  rw [lintegral_map hh S.measurable_out, lintegral_prod _ hh2.aemeasurable, lintegral_unif]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have hm : Measurable fun p : Tr n × (V n × V n) => h (S.out (m, p)) :=
    (hh.comp S.measurable_out).comp measurable_prodMk_left
  rw [lintegral_prod_symm _ hm.aemeasurable]
  refine lintegral_congr fun w => ?_
  have h2 := (S.drift m).lintegral_net one_pos one_pos one_pos (h := fun o => h (m, o, w))
    (hh.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  simp only [dens_drift] at h2
  exact h2

/-- The version for functions of messages and transcript only. -/
theorem lintegral_P' (S : Sys ι κ n) {h : ι × κ → Tr n → ℝ≥0∞} (hh : ∀ m, Measurable (h m)) :
    ∫⁻ ω, h ω.1 ω.2.1 ∂S.P = ∑ m, wt ι κ * ∫⁻ o, h m o * ENNReal.ofReal (S.F m o) := by
  have hm : Measurable fun ω : Om ι κ n => h ω.1 ω.2.1 := by
    have h1 : Measurable fun p : (ι × κ) × Tr n => h p.1 p.2 :=
      measurable_from_prod_countable_right hh
    exact h1.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  rw [S.lintegral_P hm]
  simp

/-- Uplink noise. -/
def Z (S : Sys ι κ n) (ω : Om ι κ n) : V n := ω.2.1.1 - S.s ω.1 ω.2.1.2
/-- Downlink noise at terminal `A`. -/
def ZA (S : Sys ι κ n) (ω : Om ι κ n) : V n := ω.2.1.2.1 - S.xR ω.2.1.1
/-- Downlink noise at terminal `B`. -/
def ZB (S : Sys ι κ n) (ω : Om ι κ n) : V n := ω.2.1.2.2 - S.xR ω.2.1.1

omit [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [MeasurableSpace ι]
  [DiscreteMeasurableSpace ι] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma Z_out (S : Sys ι κ n) (ω : Om ι κ n) : S.Z (S.out ω) = ω.2.1.1 := by
  have h := congrArg Prod.fst ((S.drift ω.1).net_eq ω.2.1)
  simp only [Z, out]; nth_rw 1 [h]; simp [drift, upDrift]

omit [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [MeasurableSpace ι]
  [DiscreteMeasurableSpace ι] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma ZA_out (S : Sys ι κ n) (ω : Om ι κ n) : S.ZA (S.out ω) = ω.2.1.2.1 := by
  have h := congrArg (fun p => p.2.1) ((S.drift ω.1).net_eq ω.2.1)
  simp only [ZA, out]; simp only at h; nth_rw 1 [h]; simp [drift, upDrift]

omit [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [MeasurableSpace ι]
  [DiscreteMeasurableSpace ι] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
lemma ZB_out (S : Sys ι κ n) (ω : Om ι κ n) : S.ZB (S.out ω) = ω.2.1.2.2 := by
  have h := congrArg (fun p => p.2.2) ((S.drift ω.1).net_eq ω.2.1)
  simp only [ZB, out]; simp only at h; nth_rw 1 [h]; simp [drift, upDrift]

omit [Nonempty ι] [Nonempty κ] in
/-- Measurability of functions of the message pair and other variables. -/
lemma measurable_msg {α : Type*} [MeasurableSpace α] {β : Type*} [MeasurableSpace β]
    {f : ι × κ → α → β} (hf : ∀ m, Measurable (f m)) {g : Om ι κ n → α} (hg : Measurable g) :
    Measurable fun ω : Om ι κ n => f ω.1 (g ω) := by
  have h1 : Measurable fun p : (ι × κ) × α => f p.1 p.2 :=
    measurable_from_prod_countable_right hf
  exact h1.comp (measurable_fst.prodMk hg)

omit [Nonempty ι] [Nonempty κ] in
@[fun_prop] lemma measurable_Z (S : Sys ι κ n) : Measurable S.Z := by
  have := measurable_msg (n := n) S.measurable_s
    (g := fun ω => ω.2.1.2) (by fun_prop)
  unfold Z; fun_prop

omit [Nonempty ι] [Nonempty κ] [Fintype ι] [Fintype κ] [DiscreteMeasurableSpace ι]
  [DiscreteMeasurableSpace κ] in
@[fun_prop] lemma measurable_ZA (S : Sys ι κ n) : Measurable S.ZA := by
  have := S.mR; unfold ZA; fun_prop

omit [Nonempty ι] [Nonempty κ] [Fintype ι] [Fintype κ] [DiscreteMeasurableSpace ι]
  [DiscreteMeasurableSpace κ] in
@[fun_prop] lemma measurable_ZB (S : Sys ι κ n) : Measurable S.ZB := by
  have := S.mR; unfold ZB; fun_prop

lemma integral_P (S : Sys ι κ n) {f : Om ι κ n → ℝ} (hf : Measurable f) :
    ∫ ω, f ω ∂S.P = ∫ ω, f (S.out ω) ∂(base ι κ n) :=
  integral_map S.measurable_out.aemeasurable hf.aestronglyMeasurable

lemma integrable_P (S : Sys ι κ n) {f : Om ι κ n → ℝ} (hf : Measurable f) :
    Integrable f S.P ↔ Integrable (fun ω => f (S.out ω)) (base ι κ n) :=
  integrable_map_measure hf.aestronglyMeasurable S.measurable_out.aemeasurable

/-! ### Sign flips and orthogonality -/

/-- Change the sign of coordinate `i`. -/
def flip (i : Fin n) (x : V n) : V n := fun j => if j = i then -x j else x j

lemma measurePreserving_flip (i : Fin n) (v : ℝ) :
    MeasurePreserving (flip i) (gam n v) (gam n v) := by
  have h : ∀ j : Fin n, MeasurePreserving (fun t : ℝ => if j = i then -t else t)
      (gaussianReal 0 v.toNNReal) (gaussianReal 0 v.toNNReal) := by
    intro j
    by_cases hj : j = i
    · simp only [hj, if_true]
      exact ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := v.toNNReal)⟩
    · simp only [hj, if_false]; exact MeasurePreserving.id _
  exact measurePreserving_pi _ _ h

lemma flip_flip (i : Fin n) (x : V n) : flip i (flip i x) = x := by
  funext j; by_cases hj : j = i <;> simp [flip, hj]

lemma flip_self (i : Fin n) (x : V n) : flip i x i = -x i := by simp [flip]
lemma flip_ne {i j : Fin n} (h : j ≠ i) (x : V n) : flip i x j = x j := by simp [flip, h]

lemma integral_mul_eq_zero_of_flip {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Φ : Ω → Ω}
    (hΦ : MeasurePreserving Φ μ μ) {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h1 : ∀ ω, f (Φ ω) = f ω) (h2 : ∀ ω, g (Φ ω) = -g ω) : ∫ ω, f ω * g ω ∂μ = 0 := by
  have h : ∫ ω, f ω * g ω ∂μ = ∫ ω, f (Φ ω) * g (Φ ω) ∂μ := by
    have hfg : Measurable fun ω => f ω * g ω := hf.mul hg
    conv_lhs => rw [← hΦ.map_eq]
    rw [integral_map hΦ.measurable.aemeasurable hfg.aestronglyMeasurable]
  simp only [h1, h2, mul_neg, integral_neg] at h
  linarith

/-- Flip of the uplink noise at time `i`. -/
lemma mp_flipZ (i : Fin n) : MeasurePreserving
    (fun ω : Om ι κ n => (ω.1, (flip i ω.2.1.1, ω.2.1.2), ω.2.2)) (base ι κ n) (base ι κ n) := by
  unfold base Drift.noise
  exact (MeasurePreserving.id _).prod
    (((measurePreserving_flip i 1).prod (MeasurePreserving.id _)).prod (MeasurePreserving.id _))

lemma mp_flipZA (i : Fin n) : MeasurePreserving
    (fun ω : Om ι κ n => (ω.1, (ω.2.1.1, flip i ω.2.1.2.1, ω.2.1.2.2), ω.2.2))
    (base ι κ n) (base ι κ n) := by
  unfold base Drift.noise
  exact (MeasurePreserving.id _).prod
    (((MeasurePreserving.id _).prod
      ((measurePreserving_flip i 1).prod (MeasurePreserving.id _))).prod (MeasurePreserving.id _))

lemma mp_flipZB (i : Fin n) : MeasurePreserving
    (fun ω : Om ι κ n => (ω.1, (ω.2.1.1, ω.2.1.2.1, flip i ω.2.1.2.2), ω.2.2))
    (base ι κ n) (base ι κ n) := by
  unfold base Drift.noise
  exact (MeasurePreserving.id _).prod
    (((MeasurePreserving.id _).prod
      ((MeasurePreserving.id _).prod (measurePreserving_flip i 1))).prod (MeasurePreserving.id _))

lemma mp_flipN (i : Fin n) : MeasurePreserving
    (fun ω : Om ι κ n => (ω.1, ω.2.1, (flip i ω.2.2.1, ω.2.2.2)))
    (base ι κ n) (base ι κ n) := by
  unfold base
  exact (MeasurePreserving.id _).prod
    ((MeasurePreserving.id _).prod ((measurePreserving_flip i 1).prod (MeasurePreserving.id _)))

/-- Causal functions of messages and downlink outputs. -/
def CausalD (X : ι × κ → V n × V n → V n) : Prop :=
  ∀ m i d d', AgreeD i d d' → X m d i = X m d' i

lemma orth (S : Sys ι κ n) {f g : Om ι κ n → V n} (hf : Measurable f) (hg : Measurable g)
    (i1 : Integrable (fun ω => nsq (f ω)) S.P) (i2 : Integrable (fun ω => nsq (g ω)) S.P)
    (Φ : Fin n → Om ι κ n → Om ι κ n)
    (hΦ : ∀ i, MeasurePreserving (Φ i) (base ι κ n) (base ι κ n))
    (h1 : ∀ i ω, f (S.out (Φ i ω)) i = f (S.out ω) i)
    (h2 : ∀ i ω, g (S.out (Φ i ω)) i = -g (S.out ω) i) : ∫ ω, dot (f ω) (g ω) ∂S.P = 0 := by
  have hterm : ∀ i ∈ Finset.univ, Integrable (fun ω : Om ι κ n => f ω i * g ω i) S.P := fun i _ => by
    refine (i1.add i2).mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
    have h1 : f ω i ^ 2 ≤ nsq (f ω) :=
      Finset.single_le_sum (f := fun i => f ω i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : g ω i ^ 2 ≤ nsq (g ω) :=
      Finset.single_le_sum (f := fun i => g ω i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg (|f ω i| - |g ω i|), sq_abs (f ω i), sq_abs (g ω i)]
  unfold dot
  rw [integral_finsetSum _ hterm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [S.integral_P (by fun_prop)]
  exact integral_mul_eq_zero_of_flip (hΦ i) (f := fun ω => f (S.out ω) i)
    (g := fun ω => g (S.out ω) i) (by fun_prop) (by fun_prop) (h1 i) (h2 i)

lemma dot_Z_zero (S : Sys ι κ n) {X : ι × κ → V n × V n → V n} (hX : ∀ m, Measurable (X m))
    (cX : CausalD X) (hint : Integrable (fun ω : Om ι κ n => nsq (X ω.1 ω.2.1.2)) S.P)
    (hZ : Integrable (fun ω => nsq (S.Z ω)) S.P) :
    ∫ ω, dot (X ω.1 ω.2.1.2) (S.Z ω) ∂S.P = 0 := by
  have hXm : Measurable fun ω : Om ι κ n => X ω.1 ω.2.1.2 := measurable_msg hX (by fun_prop)
  refine S.orth hXm S.measurable_Z hint hZ _ mp_flipZ (fun i ω => ?_)
    (fun i ω => by simp only [Z_out, flip_self])
  refine cX _ i _ _ fun t ht => ?_
  have := (S.drift ω.1).net_agree (i := i) (z := (flip i ω.2.1.1, ω.2.1.2)) (z' := ω.2.1)
    (fun s hs => ⟨flip_ne hs.ne _, rfl, rfl⟩) t ht
  exact this.2

lemma dot_ZA_zero (S : Sys ι κ n) (hint : Integrable (fun ω : Om ι κ n => nsq (S.xR ω.2.1.1)) S.P)
    (hZ : Integrable (fun ω => nsq (S.ZA ω)) S.P) :
    ∫ ω, dot (S.xR ω.2.1.1) (S.ZA ω) ∂S.P = 0 := by
  have hXm : Measurable fun ω : Om ι κ n => S.xR ω.2.1.1 := S.mR.comp (by fun_prop)
  refine S.orth hXm S.measurable_ZA hint hZ _ mp_flipZA (fun i ω => ?_)
    (fun i ω => by simp only [ZA_out, flip_self])
  refine S.cR i _ _ fun t ht => ?_
  exact ((S.drift ω.1).net_agree (i := i) (z := (ω.2.1.1, flip i ω.2.1.2.1, ω.2.1.2.2))
    (z' := ω.2.1) (fun s hs => ⟨rfl, flip_ne hs.ne _, rfl⟩) t ht).1

lemma dot_ZB_zero (S : Sys ι κ n) (hint : Integrable (fun ω : Om ι κ n => nsq (S.xR ω.2.1.1)) S.P)
    (hZ : Integrable (fun ω => nsq (S.ZB ω)) S.P) :
    ∫ ω, dot (S.xR ω.2.1.1) (S.ZB ω) ∂S.P = 0 := by
  have hXm : Measurable fun ω : Om ι κ n => S.xR ω.2.1.1 := S.mR.comp (by fun_prop)
  refine S.orth hXm S.measurable_ZB hint hZ _ mp_flipZB (fun i ω => ?_)
    (fun i ω => by simp only [ZB_out, flip_self])
  refine S.cR i _ _ fun t ht => ?_
  exact ((S.drift ω.1).net_agree (i := i) (z := (ω.2.1.1, ω.2.1.2.1, flip i ω.2.1.2.2))
    (z' := ω.2.1) (fun s hs => ⟨rfl, rfl, flip_ne hs.ne _⟩) t ht).1

/-- A probe noise is orthogonal to every function of messages and transcript. -/
lemma dot_N_zero (S : Sys ι κ n) {X : ι × κ → Tr n → V n} (hX : ∀ m, Measurable (X m))
    (hint : Integrable (fun ω : Om ι κ n => nsq (X ω.1 ω.2.1)) S.P)
    (hZ : Integrable (fun ω : Om ι κ n => nsq ω.2.2.1) S.P) :
    ∫ ω : Om ι κ n, dot (X ω.1 ω.2.1) ω.2.2.1 ∂S.P = 0 := by
  have hXm : Measurable fun ω : Om ι κ n => X ω.1 ω.2.1 := measurable_msg hX (by fun_prop)
  exact S.orth hXm (g := fun ω => ω.2.2.1) (by fun_prop) hint hZ _ mp_flipN (fun i ω => rfl)
    (fun i ω => by simp only [out, flip_self])

/-! ### Energies -/

lemma nsq_base (S : Sys ι κ n) {g : Om ι κ n → V n} {ζ : Om ι κ n → V n} (hg : Measurable g)
    (hζ : MeasurePreserving ζ (base ι κ n) (gam n 1)) (h : ∀ ω, g (S.out ω) = ζ ω) :
    Integrable (fun ω => nsq (g ω)) S.P ∧ ∫ ω, nsq (g ω) ∂S.P = n := by
  have hm : Measurable fun ω => nsq (g ω) := by fun_prop
  rw [S.integrable_P hm, S.integral_P hm]
  simp only [h]
  refine ⟨hζ.integrable_comp_of_integrable integrable_nsq_gam, ?_⟩
  have := integral_map (μ := base ι κ n) hζ.measurable.aemeasurable
    (f := (nsq : V n → ℝ)) measurable_nsq.aestronglyMeasurable
  rw [hζ.map_eq] at this
  rw [← this, integral_nsq_gam zero_le_one, mul_one]

lemma energy_Z (S : Sys ι κ n) :
    Integrable (fun ω => nsq (S.Z ω)) S.P ∧ ∫ ω, nsq (S.Z ω) ∂S.P = n :=
  S.nsq_base (ζ := fun ω => ω.2.1.1) S.measurable_Z (by
    unfold base Drift.noise
    exact measurePreserving_fst.comp (measurePreserving_fst.comp measurePreserving_snd)) S.Z_out

lemma energy_ZA (S : Sys ι κ n) :
    Integrable (fun ω => nsq (S.ZA ω)) S.P ∧ ∫ ω, nsq (S.ZA ω) ∂S.P = n :=
  S.nsq_base (ζ := fun ω => ω.2.1.2.1) S.measurable_ZA (by
    unfold base Drift.noise
    exact measurePreserving_fst.comp (measurePreserving_snd.comp
      (measurePreserving_fst.comp measurePreserving_snd))) S.ZA_out

lemma energy_ZB (S : Sys ι κ n) :
    Integrable (fun ω => nsq (S.ZB ω)) S.P ∧ ∫ ω, nsq (S.ZB ω) ∂S.P = n :=
  S.nsq_base (ζ := fun ω => ω.2.1.2.2) S.measurable_ZB (by
    unfold base Drift.noise
    exact measurePreserving_snd.comp (measurePreserving_snd.comp
      (measurePreserving_fst.comp measurePreserving_snd))) S.ZB_out

lemma energy_N (S : Sys ι κ n) :
    Integrable (fun ω : Om ι κ n => nsq ω.2.2.1) S.P ∧ ∫ ω : Om ι κ n, nsq ω.2.2.1 ∂S.P = n :=
  S.nsq_base (g := fun ω => ω.2.2.1) (ζ := fun ω => ω.2.2.1) (by fun_prop) (by
    unfold base
    exact measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd))
    (fun _ => rfl)

lemma integrable_nsq_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → V n}
    (hf : Measurable f) (hg : Measurable g) (h1 : Integrable (fun ω => nsq (f ω)) μ)
    (h2 : Integrable (fun ω => nsq (g ω)) μ) : Integrable (fun ω => nsq (f ω + g ω)) μ := by
  refine ((h1.const_mul 2).add (h2.const_mul 2)).mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
  exact nsq_add_le _ _

lemma integrable_nsq_smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → V n} (a : ℝ)
    (h1 : Integrable (fun ω => nsq (f ω)) μ) : Integrable (fun ω => nsq (a • f ω)) μ := by
  simp only [nsq_smul]; exact h1.const_mul _

lemma integrable_dot {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → V n}
    (hf : Measurable f) (hg : Measurable g) (h1 : Integrable (fun ω => nsq (f ω)) μ)
    (h2 : Integrable (fun ω => nsq (g ω)) μ) : Integrable (fun ω => dot (f ω) (g ω)) μ := by
  refine ((h1.add h2).div_const 2).mono' (by unfold dot; fun_prop) (ae_of_all _ fun ω => ?_)
  exact abs_dot_le _ _

lemma integral_nsq_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → V n}
    (hf : Measurable f) (hg : Measurable g) (h1 : Integrable (fun ω => nsq (f ω)) μ)
    (h2 : Integrable (fun ω => nsq (g ω)) μ) :
    ∫ ω, nsq (f ω + g ω) ∂μ =
      ∫ ω, nsq (f ω) ∂μ + 2 * ∫ ω, dot (f ω) (g ω) ∂μ + ∫ ω, nsq (g ω) ∂μ := by
  have h3 := integrable_dot hf hg h1 h2
  have h4 : Integrable (fun ω => 2 * dot (f ω) (g ω)) μ := h3.const_mul 2
  have h5 : Integrable (fun ω => nsq (f ω) + 2 * dot (f ω) (g ω)) μ := h1.add h4
  simp only [nsq_add]
  rw [integral_add h5 h2, integral_add h1 h4, integral_const_mul]

/-- **Energy of a causal signal plus uplink and probe noise.** -/
theorem energy_signal (S : Sys ι κ n) {X : ι × κ → V n × V n → V n} (hX : ∀ m, Measurable (X m))
    (cX : CausalD X) (hint : Integrable (fun ω : Om ι κ n => nsq (X ω.1 ω.2.1.2)) S.P) (a b : ℝ) :
    Integrable (fun ω : Om ι κ n => nsq (X ω.1 ω.2.1.2 + a • S.Z ω + b • ω.2.2.1)) S.P ∧
    ∫ ω : Om ι κ n, nsq (X ω.1 ω.2.1.2 + a • S.Z ω + b • ω.2.2.1) ∂S.P =
      ∫ ω : Om ι κ n, nsq (X ω.1 ω.2.1.2) ∂S.P + (a ^ 2 + b ^ 2) * n := by
  have hXm : Measurable fun ω : Om ι κ n => X ω.1 ω.2.1.2 := measurable_msg hX (by fun_prop)
  obtain ⟨iZ, eZ⟩ := S.energy_Z
  obtain ⟨iN, eN⟩ := S.energy_N
  have iaZ := integrable_nsq_smul a iZ
  have ibN := integrable_nsq_smul b iN
  have mZ : Measurable fun ω : Om ι κ n => a • S.Z ω := S.measurable_Z.const_smul a
  have mN : Measurable fun ω : Om ι κ n => b • ω.2.2.1 := by fun_prop
  have mXZ : Measurable fun ω : Om ι κ n => X ω.1 ω.2.1.2 + a • S.Z ω := hXm.add mZ
  have h1 := integrable_nsq_add hXm mZ hint iaZ
  refine ⟨integrable_nsq_add mXZ mN h1 ibN, ?_⟩
  rw [integral_nsq_add mXZ mN h1 ibN, integral_nsq_add hXm mZ hint iaZ]
  have o1 : ∫ ω : Om ι κ n, dot (X ω.1 ω.2.1.2) (a • S.Z ω) ∂S.P = 0 := by
    simp only [dot_smul_right, integral_const_mul, S.dot_Z_zero hX cX hint iZ, mul_zero]
  have o2 : ∫ ω : Om ι κ n, dot (X ω.1 ω.2.1.2 + a • S.Z ω) (b • ω.2.2.1) ∂S.P = 0 := by
    simp only [dot_smul_right, integral_const_mul]
    have h3 : ∫ ω : Om ι κ n, dot (X ω.1 ω.2.1.2 + a • S.Z ω) ω.2.2.1 ∂S.P = 0 :=
      S.dot_N_zero (X := fun m o => X m o.2 + a • (o.1 - S.s m o.2))
        (fun m => ((hX m).comp measurable_snd).add
          ((measurable_fst.sub ((S.measurable_s m).comp measurable_snd)).const_smul a)) h1 iN
    rw [h3, mul_zero]
  rw [o1, o2]
  simp only [nsq_smul, integral_const_mul, eZ, eN]
  ring

/-- Energy of the downlink output at terminal `A`. -/
theorem energy_YA (S : Sys ι κ n) (hint : Integrable (fun ω : Om ι κ n => nsq (S.xR ω.2.1.1)) S.P) :
    Integrable (fun ω : Om ι κ n => nsq ω.2.1.2.1) S.P ∧
    ∫ ω : Om ι κ n, nsq ω.2.1.2.1 ∂S.P = ∫ ω : Om ι κ n, nsq (S.xR ω.2.1.1) ∂S.P + n := by
  have hXm : Measurable fun ω : Om ι κ n => S.xR ω.2.1.1 := S.mR.comp (by fun_prop)
  obtain ⟨iZ, eZ⟩ := S.energy_ZA
  have h : ∀ ω : Om ι κ n, ω.2.1.2.1 = S.xR ω.2.1.1 + S.ZA ω := fun ω => by simp [ZA]
  simp only [fun ω : Om ι κ n => congrArg nsq (h ω)]
  refine ⟨integrable_nsq_add hXm (by fun_prop) hint iZ, ?_⟩
  rw [integral_nsq_add hXm (by fun_prop) hint iZ, S.dot_ZA_zero hint iZ, eZ]; ring

/-- Energy of the downlink output at terminal `B`. -/
theorem energy_YB (S : Sys ι κ n) (hint : Integrable (fun ω : Om ι κ n => nsq (S.xR ω.2.1.1)) S.P) :
    Integrable (fun ω : Om ι κ n => nsq ω.2.1.2.2) S.P ∧
    ∫ ω : Om ι κ n, nsq ω.2.1.2.2 ∂S.P = ∫ ω : Om ι κ n, nsq (S.xR ω.2.1.1) ∂S.P + n := by
  have hXm : Measurable fun ω : Om ι κ n => S.xR ω.2.1.1 := S.mR.comp (by fun_prop)
  obtain ⟨iZ, eZ⟩ := S.energy_ZB
  have h : ∀ ω : Om ι κ n, ω.2.1.2.2 = S.xR ω.2.1.1 + S.ZB ω := fun ω => by simp [ZB]
  simp only [fun ω : Om ι κ n => congrArg nsq (h ω)]
  refine ⟨integrable_nsq_add hXm (by fun_prop) hint iZ, ?_⟩
  rw [integral_nsq_add hXm (by fun_prop) hint iZ, S.dot_ZB_zero hint iZ, eZ]; ring

end Sys

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
