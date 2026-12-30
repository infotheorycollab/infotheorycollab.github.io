import InfoTheory.Bridge.EntropyPower
import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.Lin

/-!
# The entropy power inequality for `aX + W`, in linearized and unnormalized form
-/

open MeasureTheory Filter Real InfoTheory InfoTheory.Bridge
open scoped Topology

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov
namespace GM

/-- Standard normal density. -/
noncomputable def φ (x : ℝ) : ℝ := gaussianPdf1D 1 x

lemma φ_eq (x : ℝ) : φ x = (√(2 * π))⁻¹ * exp (-(x ^ 2) / 2) := by
  unfold φ gaussianPdf1D; rw [mul_one, mul_one, one_div]

lemma φ_pos (x : ℝ) : 0 < φ x := by rw [φ_eq]; positivity
lemma continuous_φ : Continuous φ := by
  have : φ = fun x => (√(2 * π))⁻¹ * exp (-(x ^ 2) / 2) := funext φ_eq
  rw [this]; fun_prop
lemma gauss_pdf (x : ℝ) : (gaussianDensity1D 1 one_pos).pdf (fun _ => x) = φ x := rfl
lemma gauss_pdf' (x : Fin 1 → ℝ) : (gaussianDensity1D 1 one_pos).pdf x = φ (x 0) := rfl
attribute [local irreducible] φ

lemma φ_le_one (x : ℝ) : φ x ≤ 1 := by
  rw [φ_eq]
  have h1 : (√(2 * π))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ (one_le_sqrt.2 ?_)
    have := pi_gt_three; linarith
  have h2 : exp (-(x ^ 2) / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

/-- `ψ(u) = ½ ln(a² + 2πe e^{-2u})`. -/
noncomputable def psi (a u : ℝ) : ℝ := log (a ^ 2 + 2 * π * exp 1 * exp (-2 * u)) / 2

/-- `β(u) = -ψ'(u)`. -/
noncomputable def beta (a u : ℝ) : ℝ :=
  2 * π * exp 1 * exp (-2 * u) / (a ^ 2 + 2 * π * exp 1 * exp (-2 * u))

lemma den_pos (a u : ℝ) : 0 < a ^ 2 + 2 * π * exp 1 * exp (-2 * u) := by positivity
lemma beta_pos (a u : ℝ) : 0 < beta a u := by unfold beta; positivity
lemma beta_le_one (a u : ℝ) : beta a u ≤ 1 := by
  unfold beta; rw [div_le_one (den_pos a u)]; nlinarith [sq_nonneg a]

/-- Supporting line of the convex function `ψ`. -/
lemma psi_line (a u₀ u : ℝ) : psi a u₀ - beta a u₀ * (u - u₀) ≤ psi a u := by
  set b := beta a u₀ with hb
  set A := a ^ 2 + 2 * π * exp 1 * exp (-2 * u₀) with hA
  have hA0 : 0 < A := den_pos a u₀
  have hb0 : 0 < b := beta_pos a u₀
  have hb1 : b ≤ 1 := beta_le_one a u₀
  have e1 : a ^ 2 + 2 * π * exp 1 * exp (-2 * u) = A * ((1 - b) * exp 0 + b * exp (-2 * (u - u₀))) := by
    have h1 : exp (-2 * u) = exp (-2 * u₀) * exp (-2 * (u - u₀)) := by rw [← exp_add]; congr 1; ring
    have h2 : A * b = 2 * π * exp 1 * exp (-2 * u₀) := by
      rw [hb]; unfold beta; rw [← hA]; field_simp
    have h3 : A * (1 - b) = a ^ 2 := by rw [mul_sub, h2, hA]; ring
    rw [exp_zero, mul_one, mul_add, h3, ← mul_assoc, h2, h1]; ring
  have h4 : exp (b * (-2 * (u - u₀))) ≤ (1 - b) * exp 0 + b * exp (-2 * (u - u₀)) := by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-2 * (u - u₀)))
      (sub_nonneg.2 hb1) hb0.le (by ring)
    simpa only [smul_eq_mul, mul_zero, zero_add] using this
  have h5 := log_le_log (by positivity) (mul_le_mul_of_nonneg_left h4 hA0.le)
  rw [← e1, log_mul hA0.ne' (exp_pos _).ne', log_exp] at h5
  unfold psi; rw [← hA]; linarith

/-- A one-dimensional density from a real function. -/
noncomputable def mkDens (p : ℝ → ℝ) (h0 : ∀ x, 0 ≤ p x) (hi : Integrable p) (h1 : ∫ x, p x = 1) :
    Density 1 where
  pdf x := p (x 0)
  nonneg x := h0 _
  integrable := (integrable_fin1_iff p).2 hi
  integral_one := (integral_fin1_eq p).trans h1

lemma ent_fun_eq {t : ℝ} (h : 0 ≤ t) : (if t ≤ 0 then 0 else -t * log t) = negMulLog t := by
  split_ifs with h'
  · rw [le_antisymm h' h]; simp
  · rfl

lemma ent_eq (f : Density 1) : diffEntropy f = ∫ x : ℝ, negMulLog (f.pdf fun _ => x) := by
  unfold diffEntropy
  rw [← integral_fin1_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have : (fun _ : Fin 1 => x 0) = x := by funext i; rw [Subsingleton.elim i 0]
  simp only [this]; exact ent_fun_eq (f.nonneg x)

lemma fin_ent_iff (f : Density 1) :
    HasFiniteDiffEntropy f ↔ Integrable fun x : ℝ => negMulLog (f.pdf fun _ => x) := by
  unfold HasFiniteDiffEntropy
  rw [← integrable_fin1_iff]
  refine integrable_congr (Eventually.of_forall fun x => ?_)
  have : (fun _ : Fin 1 => x 0) = x := by funext i; rw [Subsingleton.elim i 0]
  simp only [this]; exact ent_fun_eq (f.nonneg x)

lemma entropyPower_eq (f : Density 1) :
    entropyPower f = exp (2 * diffEntropy f) / (2 * π * exp 1) := by
  unfold entropyPower; simp; ring

/-- Density of `aX + W` for `X ~ r` (unnormalized) and `W ~ N(0,1)` independent. -/
noncomputable def push (a : ℝ) (r : ℝ → ℝ) (y : ℝ) : ℝ := ∫ x, r x * φ (y - a * x)

set_option maxHeartbeats 1000000 in
/-- **Linearized entropy power inequality**, normalized form. -/
theorem epi_normalized (a u₀ : ℝ) {p : ℝ → ℝ} (h0 : ∀ x, 0 ≤ p x) (hi : Integrable p)
    (h1 : ∫ x, p x = 1) (h2 : Integrable fun x => x ^ 2 * p x)
    (he : Integrable fun x => negMulLog (p x)) :
    Integrable (fun y => negMulLog (push a p y)) ∧
    (1 - beta a u₀) * (∫ x, negMulLog (p x)) + (psi a u₀ + beta a u₀ * u₀)
      ≤ ∫ y, negMulLog (push a p y) := by
  suffices H : Integrable (fun y => negMulLog (push a p y)) ∧
      (∫ x, negMulLog (p x)) + psi a (∫ x, negMulLog (p x)) ≤ ∫ y, negMulLog (push a p y) by
    refine ⟨H.1, le_trans ?_ H.2⟩
    have := psi_line a u₀ (∫ x, negMulLog (p x)); linarith
  rcases eq_or_ne a 0 with ha | ha
  · subst ha
    have e : push 0 p = φ := by
      funext y; unfold push; simp only [zero_mul, sub_zero]
      rw [integral_mul_const, h1, one_mul]
    have hG : diffEntropy (gaussianDensity1D 1 one_pos) = ∫ y, negMulLog (φ y) := by
      have h := ent_eq (gaussianDensity1D 1 one_pos)
      simp only [gauss_pdf] at h; exact h
    have hGi : Integrable fun y => negMulLog (φ y) := by
      have h := (fin_ent_iff (gaussianDensity1D 1 one_pos)).1
        (hasFiniteDiffEntropy_gaussianDensity1D one_pos)
      simp only [gauss_pdf] at h; exact h
    rw [e]
    refine ⟨hGi, le_of_eq ?_⟩
    rw [← hG, diffEntropy_gaussianDensity1D]
    unfold psi
    rw [zero_pow two_ne_zero, zero_add, log_mul (by positivity) (exp_pos _).ne', log_exp, mul_one]
    ring
  · set f := mkDens p h0 hi h1 with hf
    have hfe : HasFiniteDiffEntropy f := (fin_ent_iff f).2 he
    have hfm : HasFiniteSecondMoment f := by
      unfold HasFiniteSecondMoment
      simp only [Fin.sum_univ_one]
      exact (integrable_fin1_iff fun x => x ^ 2 * p x).2 h2
    set k := scaleDensity1D f ha with hk
    have hkpdf : ∀ x : ℝ, k.pdf (fun _ => x) = |a|⁻¹ * p (a⁻¹ * x) := fun x => rfl
    have hkm : HasFiniteSecondMoment k := by
      unfold HasFiniteSecondMoment
      simp only [Fin.sum_univ_one]
      have h3 : Integrable fun x : ℝ => x ^ 2 * (|a|⁻¹ * p (a⁻¹ * x)) := by
        have := ((integrable_comp_mul_left_iff (fun x => x ^ 2 * p x) (inv_ne_zero ha)).2 h2).const_mul
          (a ^ 2 * |a|⁻¹)
        refine this.congr (Eventually.of_forall fun x => ?_)
        simp only; field_simp
      exact (integrable_fin1_iff fun x => x ^ 2 * (|a|⁻¹ * p (a⁻¹ * x))).2 h3
    have hke : HasFiniteDiffEntropy k := by
      rw [fin_ent_iff]
      have h3 : ∀ x : ℝ, negMulLog (k.pdf fun _ => x)
          = |a|⁻¹ * negMulLog (p (a⁻¹ * x)) + negMulLog |a|⁻¹ * p (a⁻¹ * x) := by
        intro x; rw [hkpdf, negMulLog_mul]; ring
      exact (lin2 ((integrable_comp_mul_left_iff (fun x => negMulLog (p x)) (inv_ne_zero ha)).2 he)
        ((integrable_comp_mul_left_iff p (inv_ne_zero ha)).2 hi) h3).1
    have hout : ∀ y : ℝ, (awgnOutputDensity k 1 one_pos).pdf (fun _ => y) = push a p y := by
      intro y
      show densityConv k (gaussianDensity1D 1 one_pos) (fun _ => y) = _
      unfold densityConv
      have h3 : (fun x : Fin 1 → ℝ => k.pdf x * (gaussianDensity1D 1 one_pos).pdf ((fun _ => y) - x))
          = fun x => (fun t : ℝ => |a|⁻¹ * p (a⁻¹ * t) * φ (y - t)) (x 0) := by
        funext x
        have : (fun _ : Fin 1 => x 0) = x := by funext i; rw [Subsingleton.elim i 0]
        have e2 : ((fun _ => y) - fun _ : Fin 1 => x 0) = fun _ => y - x 0 := rfl
        conv_lhs => rw [← this]
        rw [e2, hkpdf, gauss_pdf]
      rw [h3, integral_fin1_eq (fun t : ℝ => |a|⁻¹ * p (a⁻¹ * t) * φ (y - t))]
      have h4 := Measure.integral_comp_mul_left (fun x => p x * φ (y - a * x)) a⁻¹
      rw [inv_inv, smul_eq_mul] at h4
      unfold push
      have h5 : (fun t : ℝ => |a|⁻¹ * p (a⁻¹ * t) * φ (y - t))
          = fun t => |a|⁻¹ * (p (a⁻¹ * t) * φ (y - a * (a⁻¹ * t))) := by
        funext t; rw [mul_inv_cancel_left₀ ha]; ring
      rw [h5, integral_const_mul, h4, ← mul_assoc, inv_mul_cancel₀ (abs_pos.2 ha).ne', one_mul]
    have hoe := hasFiniteDiffEntropy_awgnOutputDensity k hkm one_pos
    have hepi := entropyPower_awgnOutput_ge k hke hkm one_pos
    rw [entropyPower_eq, entropyPower_eq, diffEntropy_scaleDensity1D f ha hfe, ent_eq f] at hepi
    have hoI := (fin_ent_iff _).1 hoe
    rw [ent_eq (awgnOutputDensity k 1 one_pos)] at hepi
    simp_rw [hout] at hepi hoI
    refine ⟨hoI, ?_⟩
    change exp (2 * ((∫ x, negMulLog (p x)) + log |a|)) / _ + 1 ≤ _ at hepi
    set h := ∫ x, negMulLog (p x)
    set H := ∫ y, negMulLog (push a p y)
    have h6 : exp (2 * h) * (a ^ 2 + 2 * π * exp 1 * exp (-2 * h)) ≤ exp (2 * H) := by
      have e1 : exp (2 * (h + log |a|)) = exp (2 * h) * a ^ 2 := by
        rw [mul_add, exp_add, two_mul (log |a|), exp_add, exp_log (abs_pos.2 ha), ← sq, sq_abs]
      have e2 : exp (2 * h) * exp (-2 * h) = 1 := by rw [← exp_add]; simp
      rw [e1, ← sub_nonneg] at hepi
      have e3 : exp (2 * H) - exp (2 * h) * (a ^ 2 + 2 * π * exp 1 * exp (-2 * h))
          = (2 * π * exp 1) * (exp (2 * H) / (2 * π * exp 1)
            - (exp (2 * h) * a ^ 2 / (2 * π * exp 1) + 1)) := by
        rw [mul_add, show exp (2 * h) * (2 * π * exp 1 * exp (-2 * h))
          = 2 * π * exp 1 * (exp (2 * h) * exp (-2 * h)) by ring, e2]
        field_simp
      have := mul_nonneg (show 0 ≤ 2 * π * exp 1 by positivity) hepi
      linarith
    have h7 := log_le_log (mul_pos (exp_pos _) (den_pos a h)) h6
    rw [log_mul (exp_pos _).ne' (den_pos a h).ne', log_exp, log_exp] at h7
    unfold psi; linarith

set_option maxHeartbeats 1000000 in
/-- **Linearized entropy power inequality**, unnormalized form for a sub-density of mass `P`. -/
theorem epi_unnormalized (a u₀ : ℝ) {r : ℝ → ℝ} (h0 : ∀ x, 0 ≤ r x) (hi : Integrable r)
    (h2 : Integrable fun x => x ^ 2 * r x) (he : Integrable fun x => negMulLog (r x)) :
    Integrable (fun y => negMulLog (push a r y)) ∧
    beta a u₀ * negMulLog (∫ x, r x) + (1 - beta a u₀) * (∫ x, negMulLog (r x))
        + (psi a u₀ + beta a u₀ * u₀) * ∫ x, r x ≤ ∫ y, negMulLog (push a r y) := by
  set P := ∫ x, r x with hP
  have hP0 : 0 ≤ P := integral_nonneg h0
  rcases eq_or_lt_of_le hP0 with h | h
  · have hz : r =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg h0 hi).1 h.symm
    have e1 : ∀ y, push a r y = 0 := fun y => by
      unfold push; exact integral_eq_zero_of_ae (hz.mono fun x hx => by simp [hx])
    have e2 : ∫ x, negMulLog (r x) = 0 := integral_eq_zero_of_ae (hz.mono fun x hx => by simp [hx])
    simp only [e1, negMulLog_zero, integral_zero, e2, ← h, mul_zero, add_zero]
    exact ⟨integrable_zero _ _ _, le_rfl⟩
  set p : ℝ → ℝ := fun x => P⁻¹ * r x with hp
  have hrp : ∀ x, r x = P * p x := fun x => by simp only [hp]; field_simp
  have pi : Integrable p := hi.const_mul _
  have hη : ∀ t, negMulLog (P * t) = P * negMulLog t + negMulLog P * t := fun t => by
    rw [negMulLog_mul]; ring
  have pe : Integrable fun x => negMulLog (p x) := by
    refine (lin2 (F := fun x => negMulLog (p x)) (a := P⁻¹) (b := -(P⁻¹ * negMulLog P)) he pi
      fun x => ?_).1
    rw [hrp x, hη]; field_simp; ring
  have p1 : ∫ x, p x = 1 := by
    simp only [hp]; rw [integral_const_mul, ← hP]; field_simp
  have key := epi_normalized a u₀ (p := p) (fun x => mul_nonneg (inv_nonneg.2 hP0) (h0 x)) pi p1
    (by refine (h2.const_mul P⁻¹).congr (Eventually.of_forall fun x => ?_); simp only [hp]; ring) pe
  have epush : ∀ y, push a r y = P * push a p y := by
    intro y; unfold push; rw [← integral_const_mul]; congr 1; funext x; rw [hrp]; ring
  have pushI : Integrable (push a p) ∧ ∫ y, push a p y = 1 := by
    -- Fubini for the product of `p` and the shifted normal density
    have hφ : Integrable φ := by
      have := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (√(2 * π))⁻¹
      refine this.congr (Eventually.of_forall fun x => ?_)
      rw [φ_eq]; ring_nf
    have hφ1 : ∫ x, φ x = 1 := by
      have := (gaussianDensity1D 1 one_pos).integral_one
      rwa [show (gaussianDensity1D 1 one_pos).pdf = fun x => φ (x 0) from funext gauss_pdf', integral_fin1_eq] at this
    have hprod : Integrable (fun z : ℝ × ℝ => p z.1 * φ (z.2 - a * z.1)) (volume.prod volume) := by
      rw [integrable_prod_iff (by
        exact pi.aestronglyMeasurable.comp_fst.mul
          (continuous_φ.comp (by fun_prop)).aestronglyMeasurable)]
      refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
      · show Integrable fun y => p x * φ (y - a * x)
        exact (hφ.comp_sub_right (a * x)).const_mul (p x)
      refine pi.norm.congr (Eventually.of_forall fun x => ?_)
      simp only [norm_mul]
      rw [integral_const_mul]
      have : ∫ y, ‖φ (y - a * x)‖ = 1 := by
        simp_rw [Real.norm_eq_abs, abs_of_pos (φ_pos _)]
        rw [integral_sub_right_eq_self φ (a * x), hφ1]
      rw [this, mul_one]
    refine ⟨hprod.integral_prod_right, ?_⟩
    unfold push
    rw [← integral_integral_swap hprod]
    have : ∀ x, ∫ y, p x * φ (y - a * x) = p x := fun x => by
      rw [integral_const_mul, integral_sub_right_eq_self φ (a * x), hφ1, mul_one]
    simp_rw [this]; exact p1
  obtain ⟨i3, e3⟩ := lin2 (F := fun y => negMulLog (push a r y)) (a := P) (b := negMulLog P)
    key.1 pushI.1 fun y => by rw [epush, hη]
  have e4 : ∫ x, negMulLog (r x) = P * (∫ x, negMulLog (p x)) + negMulLog P := by
    rw [(lin2 (F := fun x => negMulLog (r x)) (a := P) (b := negMulLog P) pe pi
      fun x => by rw [hrp, hη]).2, p1, mul_one]
  rw [e4]
  refine ⟨i3, ?_⟩
  rw [e3, pushI.2, mul_one]
  have := mul_le_mul_of_nonneg_left key.2 hP0
  nlinarith

end GM
end InfoTheory.PaperProofs.CausalRdGaussMarkov
