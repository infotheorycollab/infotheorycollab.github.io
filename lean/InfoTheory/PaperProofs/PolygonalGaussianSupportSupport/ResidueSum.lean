import Mathlib

/-!
# The residue sum `B`, its scale `A`, and the two facts after Lemma 2
-/

open Filter Topology Metric Set Complex

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- `E(t) = -Re(t²)/2`. -/
noncomputable def Et (t : ℂ) : ℝ := -(t ^ 2).re / 2

lemma Et_eq (t : ℂ) : Et t = (t.im ^ 2 - t.re ^ 2) / 2 := by
  simp [Et, sq]

/-- The Gaussian weight of a pole. -/
noncomputable def gk (w t : ℂ) : ℂ := cexp (-(w - t) ^ 2 / 2)

/-- The residue sum `B(t)`. -/
noncomputable def Bsum (Z : Finset ℂ) (d : ℂ → ℕ) (t : ℂ) : ℂ := ∑ w ∈ Z, (d w : ℂ) * gk w t

/-- The scale `A(t)`, the largest modulus of a single Gaussian weight. -/
noncomputable def Amax (Z : Finset ℂ) (t : ℂ) : ℝ := (Z.sup fun w => ‖gk w t‖₊ : NNReal)

lemma norm_gk (w t : ℂ) : ‖gk w t‖ = Real.exp (Et t + (w * t).re - (w ^ 2).re / 2) := by
  rw [gk, Complex.norm_exp]; congr 1
  simp [Et, sq]; ring

lemma gk_ne_zero (w t : ℂ) : gk w t ≠ 0 := Complex.exp_ne_zero _

lemma le_Amax {Z : Finset ℂ} {w : ℂ} (hw : w ∈ Z) (t : ℂ) : ‖gk w t‖ ≤ Amax Z t := by
  have : ‖gk w t‖₊ ≤ Z.sup fun w => ‖gk w t‖₊ := Finset.le_sup (f := fun w => ‖gk w t‖₊) hw
  exact_mod_cast this

lemma Amax_le {Z : Finset ℂ} {t : ℂ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ w ∈ Z, ‖gk w t‖ ≤ a) :
    Amax Z t ≤ a := by
  have : (Z.sup fun w => ‖gk w t‖₊) ≤ ⟨a, ha⟩ := Finset.sup_le fun w hw => h w hw
  exact_mod_cast this

lemma Amax_pos {Z : Finset ℂ} (hZ : Z.Nonempty) (t : ℂ) : 0 < Amax Z t := by
  obtain ⟨w, hw⟩ := hZ
  exact (norm_pos_iff.mpr (gk_ne_zero w t)).trans_le (le_Amax hw t)

lemma exists_eq_Amax {Z : Finset ℂ} (hZ : Z.Nonempty) (t : ℂ) : ∃ w ∈ Z, ‖gk w t‖ = Amax Z t := by
  obtain ⟨w, hw, h⟩ := Finset.exists_mem_eq_sup Z hZ (fun w => ‖gk w t‖₊)
  exact ⟨w, hw, by rw [Amax, h]; rfl⟩

lemma norm_Bsum_le (Z : Finset ℂ) (d : ℂ → ℕ) (t : ℂ) :
    ‖Bsum Z d t‖ ≤ (∑ w ∈ Z, (d w : ℝ)) * Amax Z t := by
  rw [Bsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w hw => ?_)
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (le_Amax hw t) (by positivity)

/-- The lower bound for the scale stated after the definition of `A`. -/
lemma Amax_lower {Z : Finset ℂ} (hZ : Z.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, Real.exp (Et t - C * (1 + ‖t‖)) ≤ Amax Z t := by
  obtain ⟨w, hw⟩ := hZ
  refine ⟨‖w‖ + ‖w‖ ^ 2, by positivity, fun t => (Real.exp_le_exp.mpr ?_).trans
    ((norm_gk w t).symm.le.trans (le_Amax hw t))⟩
  have h1 : -(‖w‖ * ‖t‖) ≤ (w * t).re := by
    rw [← norm_mul]; exact neg_le_of_abs_le (Complex.abs_re_le_norm _)
  have h2 : (w ^ 2).re ≤ ‖w‖ ^ 2 := by rw [← norm_pow]; exact Complex.re_le_norm _
  nlinarith [norm_nonneg w, norm_nonneg t, sq_nonneg ‖w‖, mul_nonneg (sq_nonneg ‖w‖) (norm_nonneg t)]

/-- **First fact** (contrapositive form of the slope tie): if no two pole slopes tie in the limit
direction, one summand dominates, so the sum is not small compared with its largest term. -/
theorem no_tie_lower {Z : Finset ℂ} (hZ : Z.Nonempty) {d : ℂ → ℕ} (hd : ∀ w ∈ Z, 0 < d w)
    {t : ℕ → ℂ} {r : ℕ → ℝ} (hr0 : ∀ l, 0 < r l) (hr : Tendsto r atTop atTop) {T : ℂ}
    (ht : Tendsto (fun l => (r l)⁻¹ • t l) atTop (𝓝 T))
    (hT : ∀ w ∈ Z, ∀ w' ∈ Z, w ≠ w' → ((w - w') * T).re ≠ 0) :
    ∀ᶠ l in atTop, Amax Z (t l) ≤ 2 * ‖Bsum Z d (t l)‖ := by
  classical
  obtain ⟨w₀, hw₀, hmax⟩ := Z.exists_max_image (fun w => (w * T).re) hZ
  have key : ∀ w ∈ Z, w ≠ w₀ → ∀ ε > 0, ∀ᶠ l in atTop, ‖gk w (t l)‖ ≤ ε * ‖gk w₀ (t l)‖ := by
    intro w hw hne ε hε
    have hlt : ((w - w₀) * T).re < 0 := by
      refine lt_of_le_of_ne ?_ (hT w hw w₀ hw₀ hne)
      have := hmax w hw; rw [sub_mul, Complex.sub_re]; linarith
    have h1 : Tendsto (fun l => ((w - w₀) * ((r l)⁻¹ • t l)).re) atTop (𝓝 ((w - w₀) * T).re) :=
      (Complex.continuous_re.tendsto _).comp (ht.const_mul _)
    have h2 : Tendsto (fun l => r l * ((w - w₀) * ((r l)⁻¹ • t l)).re) atTop atBot :=
      hr.atTop_mul_neg hlt h1
    have h3 := h2.eventually_le_atBot (Real.log ε + (w ^ 2).re / 2 - (w₀ ^ 2).re / 2)
    filter_upwards [h3] with l hl
    have e1 : r l * ((w - w₀) * ((r l)⁻¹ • t l)).re = (w * t l).re - (w₀ * t l).re := by
      have : (w - w₀) * ((r l)⁻¹ • t l) = (((r l)⁻¹ : ℝ) : ℂ) * (w * t l - w₀ * t l) := by
        rw [Complex.real_smul]; ring
      rw [this, Complex.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ (hr0 l).ne', one_mul,
        Complex.sub_re]
    rw [e1] at hl
    rw [norm_gk, norm_gk, ← Real.exp_log hε, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  set S : ℝ := ∑ w ∈ Z, (d w : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hall : ∀ᶠ l in atTop, ∀ w ∈ Z, w ≠ w₀ →
      ‖gk w (t l)‖ ≤ (1 / (2 * (S + 1))) * ‖gk w₀ (t l)‖ := by
    rw [Filter.eventually_all_finset]
    intro w hw
    by_cases h : w = w₀
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (key w hw h _ (by positivity)).mono fun _ h _ => h
  filter_upwards [hall] with l hl
  set g := ‖gk w₀ (t l)‖ with hg
  have hg0 : 0 ≤ g := norm_nonneg _
  have hc1 : 1 / (2 * (S + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hA : Amax Z (t l) ≤ g := Amax_le hg0 fun w hw => by
    by_cases h : w = w₀
    · rw [h]
    · exact (hl w hw h).trans (by nlinarith)
  have hsplit : Bsum Z d (t l) = (d w₀ : ℂ) * gk w₀ (t l) +
      ∑ w ∈ Z.erase w₀, (d w : ℂ) * gk w (t l) := by
    rw [Bsum, ← Finset.add_sum_erase _ _ hw₀]
  have hrest : ‖∑ w ∈ Z.erase w₀, (d w : ℂ) * gk w (t l)‖ ≤ g / 2 := by
    calc _ ≤ ∑ w ∈ Z.erase w₀, (d w : ℝ) * ((1 / (2 * (S + 1))) * g) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w hw => ?_)
          rw [norm_mul, Complex.norm_natCast]
          rw [Finset.mem_erase] at hw
          exact mul_le_mul_of_nonneg_left (hl w hw.2 hw.1) (by positivity)
      _ = (∑ w ∈ Z.erase w₀, (d w : ℝ)) * ((1 / (2 * (S + 1))) * g) := by rw [Finset.sum_mul]
      _ ≤ S * ((1 / (2 * (S + 1))) * g) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => by positivity
      _ ≤ g / 2 := by
          have : S * (1 / (2 * (S + 1))) ≤ 1 / 2 := by
            rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
          nlinarith
  have hmain : g ≤ ‖(d w₀ : ℂ) * gk w₀ (t l)‖ := by
    rw [norm_mul, Complex.norm_natCast]
    have : (1:ℝ) ≤ d w₀ := by exact_mod_cast hd w₀ hw₀
    nlinarith
  have := norm_sub_le_norm_add ((d w₀ : ℂ) * gk w₀ (t l))
    (∑ w ∈ Z.erase w₀, (d w : ℂ) * gk w (t l))
  rw [← hsplit] at this
  linarith

/-- An entire function that is not identically zero has finitely many zeros in a compact set. -/
theorem finite_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} (ha : f a ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) : {z ∈ K | f z = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK (sep_subset _ _)
  have han : AnalyticOnNhd ℂ f univ := (analyticOnNhd_univ_iff_differentiable).mpr hf
  have hfr : ∃ᶠ z in 𝓝[≠] x, f z = 0 := by
    rw [accPt_iff_frequently] at hx
    rw [frequently_nhdsWithin_iff]
    exact hx.mono fun y hy => ⟨hy.2.2, hy.1⟩
  exact ha (han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ x) hfr (mem_univ a))

/-- Exponentials with distinct complex slopes are linearly independent (Vandermonde). -/
theorem exp_indep {Z : Finset ℂ} {c : ℂ → ℂ} (h : ∀ v : ℂ, ∑ w ∈ Z, c w * cexp (w * v) = 0) :
    ∀ w ∈ Z, c w = 0 := by
  let φ : ℂ → (Multiplicative ℂ →* ℂ) := fun w =>
    { toFun := fun v => cexp (w * v.toAdd), map_one' := by simp,
      map_mul' := fun a b => by simp [mul_add, Complex.exp_add] }
  have hφ : Function.Injective φ := by
    intro w w' hww
    have h1 : ∀ v : ℂ, cexp (w * v) = cexp (w' * v) := fun v =>
      DFunLike.congr_fun hww (Multiplicative.ofAdd v)
    have h2 : HasDerivAt (fun v : ℂ => cexp (w * v)) (cexp (w * 0) * (w * 1)) 0 :=
      ((hasDerivAt_id (0:ℂ)).const_mul w).cexp
    have h3 : HasDerivAt (fun v : ℂ => cexp (w' * v)) (cexp (w' * 0) * (w' * 1)) 0 :=
      ((hasDerivAt_id (0:ℂ)).const_mul w').cexp
    rw [funext h1] at h2
    simpa using h2.unique h3
  have hli := (linearIndependent_monoidHom (Multiplicative ℂ) ℂ).comp φ hφ
  rw [linearIndependent_iff'] at hli
  refine hli Z c ?_
  funext v
  simpa [φ, Finset.sum_apply] using h v.toAdd

lemma gk_shift (w t v : ℂ) : gk w (t + v) = gk w t * cexp (w * v) * cexp (-(t * v) - v ^ 2 / 2) := by
  simp only [gk, ← Complex.exp_add]; congr 1; ring

/-- **Second fact**: along a subsequence the residue sum does not cancel on some fixed circle. -/
theorem circle_lower {Z : Finset ℂ} (hZ : Z.Nonempty) {d : ℂ → ℕ} (hd : ∀ w ∈ Z, 0 < d w)
    (t : ℕ → ℂ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ρ ∈ Ioo (1:ℝ) 2, ∃ c > 0, ∀ᶠ l in atTop,
      ∀ v : ℂ, ‖v‖ = ρ → c * Amax Z (t (ψ l) + v) ≤ ‖Bsum Z d (t (ψ l) + v)‖ := by
  classical
  -- normalized coefficient vectors
  let b : ℕ → (↥Z → ℂ) := fun l w => gk w (t l) / Amax Z (t l)
  have hAp := fun l => Amax_pos hZ (t l)
  have hbn : ∀ l w, ‖b l w‖ = ‖gk w (t l)‖ / Amax Z (t l) := fun l w => by
    simp only [b, norm_div, Complex.norm_real, Real.norm_of_nonneg (hAp l).le]
  have hb : ∀ l, b l ∈ sphere (0 : ↥Z → ℂ) 1 := by
    intro l
    rw [mem_sphere_zero_iff_norm]
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun w => ?_
      rw [hbn, div_le_one (hAp l)]; exact le_Amax w.2 _
    · obtain ⟨w, hw, h⟩ := exists_eq_Amax hZ (t l)
      refine le_trans ?_ (norm_le_pi_norm (b l) ⟨w, hw⟩)
      rw [hbn, h, div_self (hAp l).ne']
  obtain ⟨β, hβ, ψ, hψ, hψt⟩ := (isCompact_sphere (0 : ↥Z → ℂ) 1).tendsto_subseq hb
  rw [mem_sphere_zero_iff_norm] at hβ
  let c' : ℂ → ℂ := fun w => if h : w ∈ Z then (d w : ℂ) * β ⟨w, h⟩ else 0
  let F : (↥Z → ℂ) → ℂ → ℂ := fun a v => ∑ w : ↥Z, (d w : ℂ) * a w * cexp (w * v)
  have hFd : ∀ a, Differentiable ℂ (F a) := fun a => by fun_prop
  obtain ⟨v₀, hv₀⟩ : ∃ v, F β v ≠ 0 := by
    by_contra hno
    push Not at hno
    have h1 := exp_indep (Z := Z) (c := c') (fun v => by
      rw [← hno v, ← Finset.sum_coe_sort Z]
      exact Finset.sum_congr rfl fun w _ => by simp [c', w.2])
    have : β = 0 := by
      funext w
      have h2 := h1 w w.2
      simp only [c', w.2, dite_true, mul_eq_zero, Nat.cast_eq_zero] at h2
      exact h2.resolve_left (hd w w.2).ne'
    rw [this, norm_zero] at hβ; exact zero_ne_one hβ
  have hfin := finite_zeros (hFd β) hv₀ (isCompact_closedBall (0:ℂ) 2)
  obtain ⟨ρ, hρ, hρn⟩ : ∃ ρ ∈ Ioo (1:ℝ) 2, ρ ∉ norm '' {z ∈ closedBall (0:ℂ) 2 | F β z = 0} :=
    ((Ioo_infinite (by norm_num : (1:ℝ) < 2)).sdiff (hfin.image norm)).nonempty
  have hnz : ∀ v ∈ sphere (0:ℂ) ρ, F β v ≠ 0 := fun v hv h0 => hρn ⟨v, ⟨by
    rw [mem_sphere_zero_iff_norm] at hv; rw [mem_closedBall_zero_iff, hv]; exact hρ.2.le, h0⟩,
    mem_sphere_zero_iff_norm.mp hv⟩
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ v ∈ sphere (0:ℂ) ρ, m ≤ ‖F β v‖ := by
    obtain ⟨v₁, hv₁, h⟩ := (isCompact_sphere (0:ℂ) ρ).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr (by linarith [hρ.1])) (hFd β).continuous.norm.continuousOn
    exact ⟨_, norm_pos_iff.mpr (hnz v₁ hv₁), fun v hv => h hv⟩
  -- uniform bound for the exponentials
  set E : ℝ := Real.exp (∑ w ∈ Z, ‖w‖ * 2) with hE
  have hEw : ∀ w ∈ Z, ∀ v : ℂ, ‖v‖ = ρ → ‖cexp (w * v)‖ ≤ E := by
    intro w hw v hv
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, hv]
    refine le_trans ?_ (Finset.single_le_sum (f := fun w : ℂ => ‖w‖ * 2)
      (fun _ _ => by positivity) hw)
    exact mul_le_mul_of_nonneg_left hρ.2.le (norm_nonneg _)
  set S : ℝ := ∑ w : ↥Z, (d w : ℝ)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hclose : ∀ᶠ l in atTop, ‖b (ψ l) - β‖ < m / (2 * (S * E + 1)) := by
    have := Metric.tendsto_nhds.mp hψt (m / (2 * (S * E + 1))) (by positivity)
    simpa only [dist_eq_norm, Function.comp] using this
  refine ⟨ψ, hψ, ρ, hρ, m / (2 * E), by positivity, ?_⟩
  filter_upwards [hclose] with l hl v hv
  set A := Amax Z (t (ψ l)) with hA
  have hA0 : 0 < A := hAp _
  set q := cexp (-(t (ψ l) * v) - v ^ 2 / 2) with hq
  have hB : Bsum Z d (t (ψ l) + v) = A * q * F (b (ψ l)) v := by
    simp only [Bsum, F, Finset.mul_sum, gk_shift]
    rw [← Finset.sum_coe_sort Z]
    refine Finset.sum_congr rfl fun w _ => ?_
    have : (A:ℂ) ≠ 0 := by exact_mod_cast hA0.ne'
    simp only [b, ← hA, ← hq]; field_simp
  have hFl : m / 2 ≤ ‖F (b (ψ l)) v‖ := by
    have h1 : ‖F β v - F (b (ψ l)) v‖ ≤ S * E * ‖b (ψ l) - β‖ := by
      simp only [F, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      simp only [S, Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ => ?_
      have : (d w : ℂ) * β w * cexp (w * v) - d w * b (ψ l) w * cexp (w * v) =
        d w * cexp (w * v) * (β w - b (ψ l) w) := by ring
      rw [this, norm_mul, norm_mul, Complex.norm_natCast]
      have h2 : ‖β w - b (ψ l) w‖ ≤ ‖b (ψ l) - β‖ := by
        rw [norm_sub_rev]; exact norm_le_pi_norm (b (ψ l) - β) w
      have := hEw w w.2 v hv
      gcongr
    have h2 : S * E * ‖b (ψ l) - β‖ ≤ m / 2 := by
      have h3 : S * E * ‖b (ψ l) - β‖ ≤ (S * E + 1) * (m / (2 * (S * E + 1))) := by
        have : 0 ≤ S * E := by positivity
        nlinarith [norm_nonneg (b (ψ l) - β)]
      have h4 : 0 < S * E + 1 := by positivity
      refine h3.trans (le_of_eq ?_); field_simp
    have h3 := hmle v (mem_sphere_zero_iff_norm.mpr hv)
    have h4 := norm_sub_norm_le (F β v) (F (b (ψ l)) v)
    linarith
  have hAv : Amax Z (t (ψ l) + v) ≤ A * ‖q‖ * E := Amax_le (by positivity) fun w hw => by
    rw [gk_shift, norm_mul, norm_mul]
    have h1 := le_Amax hw (t (ψ l))
    have h2 := hEw w hw v hv
    calc _ ≤ A * E * ‖q‖ := by gcongr
      _ = _ := by ring
  rw [hB, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA0.le]
  calc m / (2 * E) * Amax Z (t (ψ l) + v) ≤ m / (2 * E) * (A * ‖q‖ * E) := by gcongr
    _ = A * ‖q‖ * (m / 2) := by
        have : E ≠ 0 := (Real.exp_pos _).ne'
        field_simp
    _ ≤ _ := by gcongr

end InfoTheory.PaperProofs.PolygonalGaussianSupport
