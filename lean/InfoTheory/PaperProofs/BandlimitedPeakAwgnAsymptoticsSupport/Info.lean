import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Fano
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Diag

/-! # Information of a finite centered alphabet over a vector Gaussian channel, at low energy -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-- Standard Gaussian law on `ℝ^H`. -/
noncomputable abbrev gs (H : ℕ) : Measure (Fin H → ℝ) := Measure.pi fun _ => gaussianReal 0 1

lemma map_linear_gs {H : ℕ} (c : Fin H → ℝ) :
    (gs H).map (fun z => ∑ k, c k * z k) = gaussianReal 0 (∑ k, c k ^ 2).toNNReal := by
  have hm : Measurable fun z : Fin H → ℝ => ∑ k, c k * z k := by fun_prop
  have hs : 0 ≤ ∑ k, c k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  have h1 : ∀ z : Fin H → ℝ, Complex.exp (t * ((∑ k, c k * z k : ℝ) : ℂ) * Complex.I)
      = ∏ k, Complex.exp (((t * c k : ℝ) : ℂ) * z k * Complex.I) := fun z => by
    rw [← Complex.exp_sum]; congr 1; push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod (f := fun k (x : ℝ) =>
    Complex.exp (((t * c k : ℝ) : ℂ) * x * Complex.I))]
  simp_rw [← charFun_apply_real, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  rw [Real.coe_toNNReal _ hs]
  push_cast
  simp only [mul_zero, zero_mul, zero_sub, mul_one, one_mul]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_mul]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by ring

/-- One-dimensional estimate behind the fourth-moment bound. -/
noncomputable def C0 : ℝ := 16 * 40320 * Real.exp 5 * (2 * Real.exp (25 / 2))

lemma C0_pos : 0 < C0 := by unfold C0; positivity

lemma exp_quad (t : ℝ) : |Real.exp t - 1 - t| ≤ t ^ 2 * Real.exp |t| := by
  have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  rw [abs_of_nonneg (by linarith)]
  have h2 : Real.exp t - 1 ≤ t * Real.exp t := by
    have h3 := Real.add_one_le_exp (-t)
    have h4 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos t]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · have h5 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 h
    have h6 : (1 : ℝ) ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
    have h7 : t * (Real.exp t - 1) ≤ t ^ 2 := by nlinarith
    have h8 : Real.exp t - 1 - t ≤ t * (Real.exp t - 1) := by nlinarith
    nlinarith [sq_nonneg t]

lemma psi_pointwise {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (n : ℝ) :
    (Real.exp (s * n - s ^ 2 / 2) - 1 - s * n) ^ 4
      ≤ 16 * 40320 * Real.exp 5 * s ^ 8 * (Real.exp (5 * n) + Real.exp (-5 * n)) := by
  set m := |n| + 1 with hm
  have hn := abs_nonneg n
  have hm1 : 1 ≤ m := by linarith
  set t := s * n - s ^ 2 / 2 with ht
  have htb : |t| ≤ s * m := by
    calc |t| ≤ |s * n| + |s ^ 2 / 2| := abs_sub _ _
      _ = s * |n| + s ^ 2 / 2 := by
          rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg (show 0 ≤ s ^ 2 / 2 by positivity)]
      _ ≤ _ := by rw [hm]; nlinarith
  have htm : |t| ≤ m := htb.trans (by nlinarith)
  have hE1 : (1 : ℝ) ≤ Real.exp m := Real.one_le_exp (by linarith)
  have h2 : |Real.exp t - 1 - s * n| ≤ 2 * s ^ 2 * m ^ 2 * Real.exp m := by
    have e : Real.exp t - 1 - s * n = (Real.exp t - 1 - t) - s ^ 2 / 2 := by rw [ht]; ring
    rw [e]
    calc _ ≤ |Real.exp t - 1 - t| + |s ^ 2 / 2| := abs_sub _ _
      _ ≤ t ^ 2 * Real.exp |t| + s ^ 2 / 2 := by
          rw [abs_of_nonneg (show 0 ≤ s ^ 2 / 2 by positivity)]; linarith [exp_quad t]
      _ ≤ (s * m) ^ 2 * Real.exp m + s ^ 2 * m ^ 2 * Real.exp m := by
          have h3 : t ^ 2 ≤ (s * m) ^ 2 := by rw [← sq_abs]; gcongr
          have h4 : s ^ 2 / 2 ≤ s ^ 2 * m ^ 2 * Real.exp m := by
            have : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ hm1
            have h5 : (1 : ℝ) ≤ m ^ 2 * Real.exp m := by nlinarith
            nlinarith [sq_nonneg s]
          gcongr
      _ = _ := by ring
  have h3 : m ^ 8 ≤ 40320 * Real.exp m := by
    have := Real.pow_div_factorial_le_exp m (by linarith) 8
    rw [div_le_iff₀ (by positivity)] at this
    have h8 : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [h8] at this; linarith
  have h4 : Real.exp (5 * |n|) ≤ Real.exp (5 * n) + Real.exp (-5 * n) := by
    rcases abs_cases n with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · linarith [Real.exp_pos (-5 * n)]
    · have : 5 * -n = -5 * n := by ring
      rw [this]; linarith [Real.exp_pos (5 * n)]
  calc (Real.exp t - 1 - s * n) ^ 4 = |Real.exp t - 1 - s * n| ^ 4 := (Even.pow_abs (by decide) _).symm
    _ ≤ (2 * s ^ 2 * m ^ 2 * Real.exp m) ^ 4 := by gcongr
    _ = 16 * s ^ 8 * m ^ 8 * Real.exp m ^ 4 := by ring
    _ ≤ 16 * s ^ 8 * (40320 * Real.exp m) * Real.exp m ^ 4 := by gcongr
    _ = 16 * 40320 * s ^ 8 * Real.exp (5 * m) := by
        have : Real.exp (5 * m) = Real.exp m ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; ring
    _ = 16 * 40320 * Real.exp 5 * s ^ 8 * Real.exp (5 * |n|) := by
        have : Real.exp (5 * m) = Real.exp 5 * Real.exp (5 * |n|) := by
          rw [← Real.exp_add, hm]; congr 1; ring
        rw [this]; ring
    _ ≤ _ := by gcongr

lemma integrable_exp_gauss (a : ℝ) (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x => Real.exp (a * x)) (gaussianReal μ v) := integrable_exp_mul_gaussianReal a

lemma integral_exp_gauss (a : ℝ) (v : ℝ≥0) :
    ∫ x, Real.exp (a * x) ∂(gaussianReal 0 v) = Real.exp (v * a ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) a
  simpa [mgf] using h

/-- Fourth moment of the second-order remainder of a Gaussian likelihood ratio. -/
lemma psi_moment {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    Integrable (fun x => (Real.exp (x - v / 2) - 1 - x) ^ 4) (gaussianReal 0 v.toNNReal) ∧
      ∫ x, (Real.exp (x - v / 2) - 1 - x) ^ 4 ∂(gaussianReal 0 v.toNNReal) ≤ C0 * v ^ 4 := by
  set s := Real.sqrt v with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg v
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 h1
  have hs2 : s ^ 2 = v := Real.sq_sqrt h0
  have hmap : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (s * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.coe_toNNReal v h0, hs2]
  have hc : Continuous fun x : ℝ => (Real.exp (x - v / 2) - 1 - x) ^ 4 := by fun_prop
  have hmeas : Measurable fun x : ℝ => s * x := by fun_prop
  have hdom : Integrable (fun n : ℝ => 16 * 40320 * Real.exp 5 * s ^ 8
      * (Real.exp (5 * n) + Real.exp (-5 * n))) (gaussianReal 0 1) :=
    ((integrable_exp_gauss 5 0 1).add (integrable_exp_gauss (-5) 0 1)).const_mul _
  have hpt : ∀ n : ℝ, (Real.exp (s * n - v / 2) - 1 - s * n) ^ 4 ≤ 16 * 40320 * Real.exp 5 * s ^ 8
      * (Real.exp (5 * n) + Real.exp (-5 * n)) := fun n => by
    have := psi_pointwise hs0 hs1 n; rwa [hs2] at this
  have hi : Integrable (fun n : ℝ => (Real.exp (s * n - v / 2) - 1 - s * n) ^ 4)
      (gaussianReal 0 1) :=
    hdom.mono' (by fun_prop : Continuous fun n : ℝ =>
      (Real.exp (s * n - v / 2) - 1 - s * n) ^ 4).aestronglyMeasurable
      (Eventually.of_forall fun n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (by decide) _)]; exact hpt n)
  rw [hmap]
  constructor
  · rw [integrable_map_measure hc.aestronglyMeasurable hmeas.aemeasurable]; exact hi
  · rw [integral_map hmeas.aemeasurable hc.aestronglyMeasurable]
    refine (integral_mono hi hdom hpt).trans (le_of_eq ?_)
    have e : ∫ n : ℝ, (Real.exp (5 * n) + Real.exp (-5 * n)) ∂(gaussianReal 0 1)
        = 2 * Real.exp (25 / 2) := by
      have := integral_add (integrable_exp_gauss 5 0 1) (integrable_exp_gauss (-5) 0 1)
      rw [this, integral_exp_gauss, integral_exp_gauss]; norm_num; ring
    rw [integral_const_mul, e, C0]
    have : s ^ 8 = v ^ 4 := by rw [← hs2]; ring
    rw [this]; ring

section Alphabet

variable {A : Type*} [Fintype A] {H : ℕ} (u : A → Fin H → ℝ)

/-- Correlation of the output with letter `a`. -/
noncomputable def dt (a : A) (y : Fin H → ℝ) : ℝ := ∑ k, u a k * y k

/-- Energy of letter `a`. -/
noncomputable def en (a : A) : ℝ := ∑ k, u a k ^ 2

/-- Inner product of two letters. -/
noncomputable def ov (a b : A) : ℝ := ∑ k, u a k * u b k

/-- Likelihood ratio of letter `a` against pure noise. -/
noncomputable def lr (a : A) (y : Fin H → ℝ) : ℝ := Real.exp (dt u a y - en u a / 2)

/-- Likelihood ratio of the uniform mixture against pure noise. -/
noncomputable def mix (y : Fin H → ℝ) : ℝ := (∑ a, lr u a y) / Fintype.card A

/-- Information density. -/
noncomputable def sc (a : A) (y : Fin H → ℝ) : ℝ := dt u a y - en u a / 2 - Real.log (mix u y)

/-- Mutual information of the uniform input (in nats). -/
noncomputable def blockInfo : ℝ :=
  (∑ a, ∫ z, sc u a (fun k => u a k + z k) ∂(gs H)) / Fintype.card A

variable {u}

lemma en_nonneg (a : A) : 0 ≤ en u a := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma lr_pos (a : A) (y : Fin H → ℝ) : 0 < lr u a y := Real.exp_pos _

@[fun_prop] lemma continuous_dt (a : A) : Continuous (dt u a) := by unfold dt; fun_prop

@[fun_prop] lemma continuous_lr (a : A) : Continuous (lr u a) := by unfold lr; fun_prop

@[fun_prop] lemma continuous_mix : Continuous (mix u) := by unfold mix; fun_prop

variable [Nonempty A]

lemma card_pos' : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos

lemma mix_pos (y : Fin H → ℝ) : 0 < mix u y :=
  div_pos (Finset.sum_pos (fun a _ => lr_pos a y) Finset.univ_nonempty) card_pos'

lemma continuous_sc (a : A) : Continuous (sc u a) := by
  unfold sc
  exact ((continuous_dt a).sub continuous_const).sub
    (continuous_mix.log fun y => (mix_pos y).ne')

/-- The false-alarm identity, valid for every output. -/
lemma sum_exp_sc (y : Fin H → ℝ) : ∑ a, Real.exp (sc u a y) = Fintype.card A := by
  have h1 : ∀ a, Real.exp (sc u a y) = lr u a y / mix u y := fun a => by
    rw [sc, Real.exp_sub, Real.exp_log (mix_pos y)]; rfl
  simp_rw [h1]
  rw [← Finset.sum_div, div_eq_iff (mix_pos y).ne', mix]
  field_simp [card_pos'.ne']

lemma integrable_exp_linear (c : Fin H → ℝ) (r : ℝ) :
    Integrable (fun z => Real.exp (r * ∑ k, c k * z k)) (gs H) := by
  have hm : Measurable fun z : Fin H → ℝ => ∑ k, c k * z k := by fun_prop
  have h := integrable_exp_gauss r 0 (∑ k, c k ^ 2).toNNReal
  rw [← map_linear_gs c, integrable_map_measure (by fun_prop) hm.aemeasurable] at h
  exact h

lemma integral_exp_linear (c : Fin H → ℝ) :
    ∫ z, Real.exp (∑ k, c k * z k) ∂(gs H) = Real.exp ((∑ k, c k ^ 2) / 2) := by
  have hm : Measurable fun z : Fin H → ℝ => ∑ k, c k * z k := by fun_prop
  have h := integral_exp_gauss 1 (∑ k, c k ^ 2).toNNReal
  rw [← map_linear_gs c, integral_map hm.aemeasurable (by fun_prop),
    Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
  simpa using h

lemma lr_mul (a b : A) (z : Fin H → ℝ) :
    lr u a z * lr u b z = Real.exp (-(en u a + en u b) / 2)
      * Real.exp (∑ k, (u a k + u b k) * z k) := by
  rw [lr, lr, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [dt, add_mul, Finset.sum_add_distrib]; ring

lemma integrable_lr (a : A) : Integrable (lr u a) (gs H) := by
  have h := (integrable_exp_linear (u a) 1).const_mul (Real.exp (-(en u a / 2)))
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [lr, dt]; rw [← Real.exp_add]; congr 1; ring

lemma integral_lr (a : A) : ∫ z, lr u a z ∂(gs H) = 1 := by
  have h1 : ∀ z, lr u a z = Real.exp (-(en u a / 2)) * Real.exp (∑ k, u a k * z k) := fun z => by
    simp only [lr, dt]; rw [← Real.exp_add]; congr 1; ring
  simp_rw [h1]
  rw [integral_const_mul, integral_exp_linear, ← Real.exp_add, en]; simp

lemma integrable_lr_mul (a b : A) : Integrable (fun z => lr u a z * lr u b z) (gs H) := by
  simp_rw [lr_mul]
  have := integrable_exp_linear (fun k => u a k + u b k) 1
  simp only [one_mul] at this
  exact this.const_mul _

lemma integral_lr_mul (a b : A) :
    ∫ z, lr u a z * lr u b z ∂(gs H) = Real.exp (ov u a b) := by
  simp_rw [lr_mul]
  rw [integral_const_mul, integral_exp_linear, ← Real.exp_add]
  congr 1
  have : ∑ k, (u a k + u b k) ^ 2 = en u a + 2 * ov u a b + en u b := by
    simp only [en, ov, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this]; ring

/-- Change of variables to the pure-noise law. -/
lemma shift_eq (a : A) (f : (Fin H → ℝ) → ℝ) (hf : Continuous f) :
    ∫ z, f (fun k => u a k + z k) ∂(gs H) = ∫ z, lr u a z * f z ∂(gs H) := by
  have hm : Measurable fun z : Fin H → ℝ => fun k => u a k + z k := by fun_prop
  have h1 : (gs H).map (fun z k => u a k + z k) = Measure.pi fun k => gaussianReal (u a k) 1 := by
    rw [Measure.pi_map_pi fun k => (measurable_const_add (u a k)).aemeasurable]
    congr 1; funext k; rw [gaussianReal_map_const_add, zero_add]
  have h2 := pi_gaussian_eq_withDensity (u a) (v := fun _ => 1) fun _ => one_pos
  have h3 : ∀ z : Fin H → ℝ, ∑ k, llr (u a k) 1 (z k) = dt u a z - en u a / 2 := fun z => by
    simp only [llr, dt, en, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  simp_rw [h3, Real.toNNReal_one] at h2
  have h4 : ∫ z, f (fun k => u a k + z k) ∂(gs H)
      = ∫ y, f y ∂((gs H).map fun z k => u a k + z k) :=
    (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm
  rw [h4, h1, h2, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]; rfl

end Alphabet

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
