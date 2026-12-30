import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussLaw
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Laws of additive statistics of i.i.d. finite samples and their Gaussian limits

`pushM q n X` is the law of `X (Y₁,…,Yₙ)` for i.i.d. finite-alphabet `Yᵣ ~ q`. For additive
statistics the characteristic function is an `n`-th power, so the Gaussian limit for triangular
arrays follows from Lévy's theorem by a direct second-order expansion.
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp Complex

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {α : Type*} [Fintype α]

section Push
variable {E : Type*} [MeasurableSpace E]

/-- Law of `X(Y₁,…,Yₙ)` for i.i.d. `Yᵣ ~ q`. -/
noncomputable def pushM (q : α → ℝ) (n : ℕ) (X : (Fin n → α) → E) : Measure E :=
  ∑ y : Fin n → α, ENNReal.ofReal (∏ r, q (y r)) • Measure.dirac (X y)

lemma lintegral_pushM [MeasurableSingletonClass E] (q : α → ℝ) (n : ℕ) (X : (Fin n → α) → E)
    (f : E → ℝ≥0∞) :
    ∫⁻ x, f x ∂(pushM q n X) = ∑ y : Fin n → α, ENNReal.ofReal (∏ r, q (y r)) * f (X y) := by
  rw [pushM, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun y _ => by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

lemma sum_prod_iid (q : α → ℝ) (hq : ∑ a, q a = 1) (n : ℕ) :
    ∑ y : Fin n → α, ∏ r, q (y r) = 1 := by
  rw [← Fintype.sum_pow, hq, one_pow]

lemma pushM_prob {q : α → ℝ} (h0 : ∀ a, 0 ≤ q a) (h1 : ∑ a, q a = 1) (n : ℕ)
    (X : (Fin n → α) → E) : IsProbabilityMeasure (pushM q n X) := by
  constructor
  rw [pushM, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => Finset.prod_nonneg fun r _ => h0 _,
    sum_prod_iid q h1, ENNReal.ofReal_one]

/-- `pushM` as a bundled probability measure. -/
noncomputable def pushP {q : α → ℝ} (h0 : ∀ a, 0 ≤ q a) (h1 : ∑ a, q a = 1) (n : ℕ)
    (X : (Fin n → α) → E) : ProbabilityMeasure E := ⟨pushM q n X, pushM_prob h0 h1 n X⟩

@[simp] lemma coe_pushP {q : α → ℝ} (h0 : ∀ a, 0 ≤ q a) (h1 : ∑ a, q a = 1) (n : ℕ)
    (X : (Fin n → α) → E) : (pushP h0 h1 n X : Measure E) = pushM q n X := rfl

end Push

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `gN` as a bundled probability measure. -/
noncomputable def gNP (m : κ → ℝ) (S : Matrix κ κ ℝ) : ProbabilityMeasure (EuclideanSpace ℝ κ) :=
  ⟨gN m S, inferInstance⟩

@[simp] lemma coe_gNP (m : κ → ℝ) (S : Matrix κ κ ℝ) : (gNP m S : Measure _) = gN m S := rfl

lemma charFun_pushM {q : α → ℝ} (h0 : ∀ a, 0 ≤ q a) (n : ℕ) (c : α → EuclideanSpace ℝ κ)
    (t : EuclideanSpace ℝ κ) :
    charFun (pushM q n fun y => ∑ r, c (y r)) t =
      (∑ a, (q a : ℂ) * cexp (inner ℝ (c a) t * I)) ^ n := by
  rw [charFun_apply, pushM, integral_finsetSum_measure, Fintype.sum_pow]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (Finset.prod_nonneg fun r _ => h0 _), Finset.prod_mul_distrib, ← Complex.exp_sum,
      sum_inner, Complex.real_smul]
    push_cast
    rw [Finset.sum_mul]
  · intro y _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- `(1+g_j)^{N_j} → e^t` when `N_j → ∞` and `N_j g_j → t`. -/
lemma tendsto_one_add_pow_exp' {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {g : ℕ → ℂ} {t : ℂ}
    (h : Tendsto (fun j => (N j : ℂ) * g j) atTop (𝓝 t)) :
    Tendsto (fun j => (1 + g j) ^ N j) atTop (𝓝 (cexp t)) := by
  have hNr : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hN0 : ∀ᶠ j in atTop, (N j : ℂ) ≠ 0 := by
    filter_upwards [hN.eventually_gt_atTop 0] with j hj; exact_mod_cast hj.ne'
  have hinv : Tendsto (fun j => ((N j : ℂ))⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hNr)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
    simpa [Function.comp_def] using h2
  have hg : Tendsto g atTop (𝓝 0) := by
    have h1 := hinv.mul h
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hN0] with j hj
    rw [← mul_assoc, inv_mul_cancel₀ hj, one_mul]
  -- `log(1+g) = g + o(g)`
  have hlog : (fun z : ℂ => Complex.log (1 + z) - z) =o[𝓝 0] fun z => z := by
    have hd : HasDerivAt (fun z : ℂ => Complex.log (1 + z)) 1 0 := by
      have h1 : HasDerivAt (fun z : ℂ => 1 + z) 1 0 := (hasDerivAt_id (0:ℂ)).const_add 1
      have h2 := h1.clog (by simp)
      simpa using h2
    have := hd.isLittleO
    simpa using this
  have hlog' := hlog.comp_tendsto hg
  have h3 : (fun j => (N j : ℂ) * (Complex.log (1 + g j) - g j)) =o[atTop] fun _ => (1 : ℂ) := by
    have h4 : (fun j => (N j : ℂ) * (Complex.log (1 + g j) - g j)) =o[atTop]
        fun j => (N j : ℂ) * g j := (Asymptotics.isBigO_refl _ _).mul_isLittleO hlog'
    exact h4.trans_isBigO (h.isBigO_one ℂ)
  have h5 : Tendsto (fun j => (N j : ℂ) * Complex.log (1 + g j)) atTop (𝓝 t) := by
    have := ((Asymptotics.isLittleO_one_iff ℂ).mp h3).add h
    rw [zero_add] at this
    exact this.congr fun j => by ring
  refine ((Complex.continuous_exp.tendsto t).comp h5).congr' ?_
  have hne : ∀ᶠ j in atTop, 1 + g j ≠ 0 := by
    have : Tendsto (fun j => 1 + g j) atTop (𝓝 (1 + 0)) := hg.const_add 1
    exact this.eventually_ne (by simp)
  filter_upwards [hne] with j hj
  rw [Function.comp, Complex.exp_nat_mul, Complex.exp_log hj]

/-- Second-order expansion of `e^{iu}` along a triangular array. -/
lemma tendsto_exp_remainder {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} {v : ℝ}
    (h : Tendsto (fun j => Real.sqrt (N j) * u j) atTop (𝓝 v)) :
    Tendsto (fun j => (N j : ℂ) * (cexp (u j * I) - 1 - u j * I)) atTop (𝓝 (-(v ^ 2 / 2 : ℝ))) := by
  have hNr : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hsq : Tendsto (fun j => (N j : ℝ) * u j ^ 2) atTop (𝓝 (v ^ 2)) := by
    refine (h.pow 2).congr fun j => ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hs : Tendsto (fun j => Real.sqrt (N j)) atTop atTop := Real.tendsto_sqrt_atTop.comp hNr
  have hu : Tendsto u atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp hs).mul h
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with j hj
    simp only [Function.comp]
    rw [← mul_assoc, inv_mul_cancel₀ hj.ne', one_mul]
  -- `(e^{iu} - 1 - iu + u²/2)` is `O(|u|³)`
  have hrem : ∀ x : ℝ, |x| ≤ 1 → ‖cexp (x * I) - 1 - x * I + (x ^ 2 / 2 : ℝ)‖ ≤ |x| ^ 3 := by
    intro x hx
    have h1 := Complex.exp_bound (x := x * I) (by simpa using hx) (n := 3) (by norm_num)
    have h2 : ∑ m ∈ Finset.range 3, ((x : ℂ) * I) ^ m / (m.factorial : ℂ) =
        1 + x * I - (x ^ 2 / 2 : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial, mul_pow]; ring
    rw [h2] at h1
    have h3 : cexp (x * I) - 1 - x * I + (x ^ 2 / 2 : ℝ) =
        cexp (x * I) - (1 + x * I - (x ^ 2 / 2 : ℝ)) := by ring
    rw [h3]
    refine h1.trans ?_
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have : (0:ℝ) ≤ |x| ^ 3 := by positivity
    norm_num [Nat.factorial]
    nlinarith
  have hz : Tendsto (fun j => (N j : ℂ) * (cexp (u j * I) - 1 - u j * I + (u j ^ 2 / 2 : ℝ)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun j => (N j : ℝ) * u j ^ 2 * |u j|) atTop (𝓝 0) := by
      have := hsq.mul hu.abs
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hb
    have hle : ∀ᶠ j in atTop, |u j| ≤ 1 := by
      have := hu.abs; rw [abs_zero] at this
      exact this.eventually_le_const one_pos
    filter_upwards [hle] with j hj
    rw [norm_mul, Complex.norm_natCast]
    calc (N j : ℝ) * ‖_‖ ≤ N j * |u j| ^ 3 := by gcongr; exact hrem _ hj
      _ = _ := by rw [← sq_abs (u j)]; ring
  have h2 : Tendsto (fun j => (((N j : ℝ) * u j ^ 2 / 2 : ℝ) : ℂ)) atTop (𝓝 ((v ^ 2 / 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hsq.div_const 2)
  have h3 := hz.sub h2
  rw [zero_sub] at h3
  refine h3.congr fun j => ?_
  push_cast; ring

/-- **Gaussian limit for additive statistics of i.i.d. finite triangular arrays.** -/
theorem tendsto_pushM_gaussian {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {q : ℕ → α → ℝ}
    {q₀ : α → ℝ} (h0 : ∀ j a, 0 ≤ q j a) (h1 : ∀ j, ∑ a, q j a = 1)
    (hq : ∀ a, Tendsto (fun j => q j a) atTop (𝓝 (q₀ a)))
    {c : ℕ → α → EuclideanSpace ℝ κ} {v : α → κ → ℝ} {m : κ → ℝ}
    (hc : ∀ a i, Tendsto (fun j => Real.sqrt (N j) * (c j a).ofLp i) atTop (𝓝 (v a i)))
    (hm : ∀ i, Tendsto (fun j => (N j : ℝ) * ∑ a, q j a * (c j a).ofLp i) atTop (𝓝 (m i)))
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) (hSe : ∀ i i', S i i' = ∑ a, q₀ a * (v a i * v a i')) :
    Tendsto (fun j => pushP (h0 j) (h1 j) (N j) fun y => ∑ r, c j (y r)) atTop (𝓝 (gNP m S)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  simp only [coe_pushP, coe_gNP]
  rw [charFun_gN hS]
  let u : ℕ → α → ℝ := fun j a => ∑ i, (c j a).ofLp i * t.ofLp i
  let w : α → ℝ := fun a => ∑ i, v a i * t.ofLp i
  have hin : ∀ j a, inner ℝ (c j a) t = u j a := fun j a => by
    rw [inner_eq_dot]; simp [u, dotProduct]
  have hu : ∀ a, Tendsto (fun j => Real.sqrt (N j) * u j a) atTop (𝓝 (w a)) := by
    intro a
    have := tendsto_finsetSum Finset.univ fun i _ => (hc a i).mul_const (t.ofLp i)
    refine this.congr fun j => ?_
    simp only [u, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hmu : Tendsto (fun j => (N j : ℝ) * ∑ a, q j a * u j a) atTop (𝓝 (∑ i, m i * t.ofLp i)) := by
    have := tendsto_finsetSum Finset.univ fun i _ => (hm i).mul_const (t.ofLp i)
    refine this.congr fun j => ?_
    simp only [u, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  have hR : Tendsto (fun j => ∑ a, (q j a : ℂ) * ((N j : ℂ) * (cexp (u j a * I) - 1 - u j a * I)))
      atTop (𝓝 (∑ a, (q₀ a : ℂ) * (-(w a ^ 2 / 2 : ℝ)))) :=
    tendsto_finsetSum _ fun a _ =>
      ((Complex.continuous_ofReal.tendsto _).comp (hq a)).mul (tendsto_exp_remainder hN (hu a))
  have hmC : Tendsto (fun j => (((N j : ℝ) * ∑ a, q j a * u j a : ℝ) : ℂ) * I) atTop
      (𝓝 ((∑ i, m i * t.ofLp i : ℝ) * I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hmu).mul_const I
  have hsum := hmC.add hR
  have hexp := tendsto_one_add_pow_exp' hN
    (g := fun j => ∑ a, (q j a : ℂ) * cexp (u j a * I) - 1) (hsum.congr fun j => by
      have h1C : ∑ a, (q j a : ℂ) = 1 := by exact_mod_cast h1 j
      have : ∑ a, (q j a : ℂ) * cexp (u j a * I) - 1 =
          ∑ a, (q j a : ℂ) * (cexp (u j a * I) - 1) := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_one, h1C]
      rw [this]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring)
  convert hexp using 1
  · funext j
    rw [charFun_pushM (h0 j)]
    simp only [hin]
    congr 1; ring
  · congr 2
    have e1 : ∑ i, m i * t.ofLp i = m ⬝ᵥ t.ofLp := rfl
    have e2 : (∑ a, (q₀ a : ℂ) * (-(w a ^ 2 / 2 : ℝ))) = -((t.ofLp ⬝ᵥ S *ᵥ t.ofLp / 2 : ℝ) : ℂ) := by
      have : t.ofLp ⬝ᵥ S *ᵥ t.ofLp = ∑ a, q₀ a * w a ^ 2 := by
        simp only [dotProduct, mulVec, hSe, w, sq, Finset.sum_mul, Finset.mul_sum]
        calc _ = ∑ i, ∑ a, ∑ i', t.ofLp i * (q₀ a * (v a i * v a i') * t.ofLp i') :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a, ∑ i, ∑ i', t.ofLp i * (q₀ a * (v a i * v a i') * t.ofLp i') := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun i' _ => by ring
      rw [this]
      push_cast
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e2, e1, dotProduct_comm m]
    push_cast; ring

/-- Portmanteau lower bound for nonnegative continuous functions. -/
lemma lintegral_le_liminf_of_tendsto {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [HasOuterApproxClosed E] {μ : ℕ → ProbabilityMeasure E}
    {μ₀ : ProbabilityMeasure E} (h : Tendsto μ atTop (𝓝 μ₀)) {f : E → ℝ} (hf : Continuous f)
    (hf0 : 0 ≤ f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(μ₀ : Measure E) ≤
      liminf (fun j => ∫⁻ x, ENNReal.ofReal (f x) ∂(μ j : Measure E)) atTop :=
  lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hf hf0
    fun _ hU => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hU

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
