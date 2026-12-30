import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.Strips
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.RectIntegral

/-!
# The edge exponential sum and (eq:edge)
-/

open Filter Topology Metric Set Complex MeasureTheory

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

open Classical in
/-- Support atoms on the edge with normal `n`. -/
noncomputable def face (V : Finset (ℝ × ℝ)) (n : ℝ × ℝ) : Finset (ℝ × ℝ) :=
  V.filter fun x => dot n x = hh V n

/-- `D_j` with an extra real weight `g`. -/
noncomputable def DD (μ : Measure (ℝ × ℝ)) (V : Finset (ℝ × ℝ)) (n : ℝ × ℝ) (g : ℝ × ℝ → ℝ) :
    ℂ → ℂ := ES (face V n) (fun x => μ.real {x} * gw x * g x) (fun x => dot (tr n) x)

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {r : ℝ} {V : Finset (ℝ × ℝ)} {L r₀ : ℝ}

lemma DD_differentiable (n : ℝ × ℝ) (g : ℝ × ℝ → ℝ) : Differentiable ℂ (DD μ V n g) :=
  ES_differentiable _ _ _

lemma DD_deriv (n : ℝ × ℝ) (w : ℂ) :
    deriv (DD μ V n fun _ => 1) w = DD μ V n (fun x => dot (tr n) x) w := by
  unfold DD
  rw [(ES_hasDerivAt _ _ _ w).deriv]
  simp only [mul_one]

/-- A linear weight reduces to `D` and `D'`. -/
lemma DD_linear {n : ℝ × ℝ} {g : ℝ × ℝ → ℝ} {α β : ℝ}
    (hg : ∀ x, g x = α * dot n x + β * dot (tr n) x) (w : ℂ) :
    DD μ V n g w = α * hh V n * DD μ V n (fun _ => 1) w +
      β * deriv (DD μ V n fun _ => 1) w := by
  classical
  rw [DD_deriv]
  unfold DD ES
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 : dot n x = hh V n := (Finset.mem_filter.mp hx).2
  simp only [hg, h1]; push_cast; ring

lemma finset_integral (F : Finset (ℝ × ℝ)) {f : ℝ × ℝ → ℂ} (hf : Integrable f μ) :
    ∫ x in (F : Set (ℝ × ℝ)), f x ∂μ = ∑ x ∈ F, μ.real {x} • f x := by
  have h : (F : Set (ℝ × ℝ)) = ⋃ x ∈ F, {x} := by ext; simp
  rw [h, integral_biUnion_finset F (fun x _ => measurableSet_singleton x) ?_
    fun x _ => hf.integrableOn]
  · exact Finset.sum_congr rfl fun x _ => by rw [integral_singleton]
  · intro x _ y _ hxy
    simpa [Function.onFun] using hxy

lemma lap_arg {n : ℝ × ℝ} (z w : ℂ) (x : ℝ × ℝ) :
    (fr n z w).1 * x.1 + (fr n z w).2 * x.2 = z * dot n x + w * dot (tr n) x := by
  simp only [fr, dot, tr]; push_cast; ring

/-- **Equation (eq:edge).** -/
theorem edge_approx (H : Hull μ V) (hμ : Bdd μ r) : ∃ δ > 0, ∀ n ∈ edges V, ∀ g : ℝ × ℝ → ℝ,
    Continuous g → ∀ C : ℝ, 0 ≤ C → (∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → |g x| ≤ C) →
    ∀ z w : ℂ, 0 ≤ z.re →
    ‖cexp (-(hh V n * z)) * Mg μ (fun x => (g x : ℂ)) (fr n z w) - DD μ V n g w‖ ≤
      C * Real.exp (-(δ * z.re) + 2 * r * |w.re|) := by
  classical
  obtain ⟨δ, hδ, hgap⟩ := edge_gap H
  refine ⟨δ, hδ, fun n hn g hg C hC0 hC z w hz => ?_⟩
  have hu := (edge_two hn).1
  have hr := bdd_nonneg hμ
  have hC' : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖(g x : ℂ)‖ ≤ C := fun x hx => by
    rw [Complex.norm_real]; exact hC x hx
  have hi : Integrable (fun x : ℝ × ℝ => (g x : ℂ) * gw x *
      cexp ((fr n z w).1 * x.1 + (fr n z w).2 * x.2)) μ :=
    (mg_ok hμ (Complex.continuous_ofReal.comp hg) hC').integrable (fr n z w)
  set F : Set (ℝ × ℝ) := (face V n : Set (ℝ × ℝ)) with hF
  have hFm : MeasurableSet F := (face V n).measurableSet
  have h1 : Mg μ (fun x => (g x : ℂ)) (fr n z w) =
      (∫ x in F, (g x : ℂ) * gw x * cexp ((fr n z w).1 * x.1 + (fr n z w).2 * x.2) ∂μ) +
      ∫ x in Fᶜ, (g x : ℂ) * gw x * cexp ((fr n z w).1 * x.1 + (fr n z w).2 * x.2) ∂μ :=
    (integral_add_compl hFm hi).symm
  have h2 : cexp (-(hh V n * z)) *
      ∫ x in F, (g x : ℂ) * gw x * cexp ((fr n z w).1 * x.1 + (fr n z w).2 * x.2) ∂μ =
      DD μ V n g w := by
    rw [hF, finset_integral _ hi, DD, ES, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have h3 : dot n x = hh V n := (Finset.mem_filter.mp hx).2
    rw [lap_arg, h3, Complex.exp_add, Complex.real_smul]
    have h4 : cexp (-(hh V n * z)) * cexp (z * hh V n) = 1 := by
      rw [← Complex.exp_add]; simp [mul_comm]
    push_cast
    linear_combination (μ.real {x} * g x * gw x * cexp (w * dot (tr n) x)) * h4
  rw [h1, mul_add, h2, add_sub_cancel_left, ← integral_const_mul]
  have h5 : ∀ᵐ x ∂(μ.restrict Fᶜ), ‖cexp (-(hh V n * z)) *
      ((g x : ℂ) * gw x * cexp ((fr n z w).1 * x.1 + (fr n z w).2 * x.2))‖ ≤
      C * Real.exp (-(δ * z.re) + 2 * r * |w.re|) := by
    have := ae_restrict_of_ae (s := Fᶜ) ((hgap n hn).and hμ)
    filter_upwards [this, ae_restrict_mem hFm.compl] with x hx hxF
    obtain ⟨hx1, hx2⟩ := hx
    have h6 : dot n x ≤ hh V n - δ := hx1.resolve_left fun h => hxF
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr h))
    rw [lap_arg, norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
      Complex.norm_real (gw x), Real.norm_of_nonneg (gw_pos x).le]
    have h7 : (-(hh V n * z : ℂ)).re = -(hh V n * z.re) := by simp
    have h8 : (z * dot n x + w * dot (tr n) x : ℂ).re = z.re * dot n x + w.re * dot (tr n) x := by
      simp
    have h9 : w.re * dot (tr n) x ≤ 2 * r * |w.re| := (le_abs_self _).trans (by
      rw [abs_mul]
      have := (abs_dot_le (tr n) x).trans (mul_le_mul
        ((l1_tr n).le.trans (l1_unit hu).2) hx2 (l1_nonneg _) (by norm_num))
      nlinarith [abs_nonneg w.re])
    rw [h7, h8]
    calc Real.exp (-(hh V n * z.re)) * (‖(g x : ℂ)‖ * gw x *
          Real.exp (z.re * dot n x + w.re * dot (tr n) x))
        ≤ Real.exp (-(hh V n * z.re)) * (C * 1 *
          Real.exp (z.re * dot n x + w.re * dot (tr n) x)) := by
          have := hC' x hx2
          have := gw_le_one x
          have := (gw_pos x).le
          gcongr
      _ = C * Real.exp (-(hh V n * z.re) + (z.re * dot n x + w.re * dot (tr n) x)) := by
          rw [Real.exp_add (-(hh V n * z.re))]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
          have := mul_le_mul_of_nonneg_left h6 hz
          linarith
  refine (norm_integral_le_of_norm_le_const h5).trans ?_
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [Measure.real, Measure.restrict_apply_univ]
  exact measureReal_le_one

/-! ### Good points in a tube -/

lemma reP_fr (n : ℝ × ℝ) (z w : ℂ) : reP (fr n z w) = rot n (z.re, w.re) := by
  refine Prod.ext ?_ ?_ <;> simp [reP, fr, rot] <;> ring
lemma imP_fr (n : ℝ × ℝ) (z w : ℂ) : imP (fr n z w) = rot n (z.im, w.im) := by
  refine Prod.ext ?_ ?_ <;> simp [imP, fr, rot] <;> ring

lemma strip_good (T : Tube μ V L r₀) {n : ℝ × ℝ} (hn : n ∈ edges V) {z w : ℂ}
    (hz : R2 L r₀ ≤ z.re) (hw : |w.re| ≤ 2 * L) (h : w.im = 0 ∨ L / 2 ≤ |w.re|) :
    Good μ (fr n z w) := by
  have hL := T.Lpos; have hr := T.rpos
  have hu := (edge_two hn).1
  obtain ⟨d1, d2⟩ := dot_rot hu (z.re, w.re)
  obtain ⟨e1, e2⟩ := dot_rot hu (z.im, w.im)
  unfold R2 at hz
  rcases h with h | h
  · refine T.edge n hn _ ?_ ?_ ?_
    · rw [reP_fr, d1]; simp only; linarith
    · rw [reP_fr, d2]; exact hw
    · rw [imP_fr, e2]; exact h
  · set y := rot n (z.re, w.re) with hy
    have hl : z.re ≤ 2 * l1 y := by
      have h1 := (le_abs_self _).trans (abs_dot_le y n)
      rw [d1] at h1
      have h2 := (l1_unit hu).2
      have h3 := l1_nonneg y
      simp only at h1; nlinarith
    refine T.far _ ?_ fun n' hn' h1 => ?_
    · rw [reP_fr, ← hy]; linarith
    · rw [reP_fr, ← hy] at h1 ⊢
      by_contra hcon
      have hpos := not_le.mp hcon
      by_cases hne : n' = n
      · rw [hne, d2] at h1; simp only at h1; linarith
      · have h3 := l1_frame (edge_two hn').1 y
        rw [abs_of_pos hpos] at h3
        refine T.disj n hn n' hn' (Ne.symm hne) y ?_ ?_ (by linarith) (by linarith)
        · rw [d1]; simp only; linarith
        · rw [d2]; exact hw

lemma mr_lower (hμ : Bdd μ r) {v : ℝ × ℝ} {c : ℝ} (hc : c ≤ μ.real {v} * gw v) (y : ℝ × ℝ) :
    c * Real.exp (dot y v) ≤ Mr μ y := by
  have hwi := mr_integrable hμ y
  have a1 := setIntegral_le_integral (s := {v}) hwi (Eventually.of_forall fun x =>
    (mul_pos (gw_pos x) (Real.exp_pos _)).le)
  rw [integral_singleton, smul_eq_mul, ← mul_assoc] at a1
  exact (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)).trans a1

lemma face_nonempty {n : ℝ × ℝ} (hn : n ∈ edges V) : ∃ v ∈ V, dot n v = hh V n := by
  obtain ⟨-, v, hv, -, -, -, h, -⟩ := edge_two hn; exact ⟨v, hv, h⟩

/-- Quantitative nonvanishing of `D` on the real core and on the bands of vertex dominance. -/
lemma DD_lower (H : Hull μ V) (T : Tube μ V L r₀) : ∃ c > 0, ∀ n ∈ edges V, ∀ w : ℂ,
    |w.re| ≤ 2 * L → (w.im = 0 ∨ L / 2 ≤ |w.re|) → c ≤ ‖DD μ V n (fun _ => 1) w‖ := by
  obtain ⟨r, hμ⟩ := H.bdd
  obtain ⟨c, hc, hcw⟩ := weight_pos H
  obtain ⟨δ, hδ, happ⟩ := edge_approx H hμ
  have hL := T.Lpos
  have hr := bdd_nonneg hμ
  refine ⟨c / 2 * Real.exp (-(4 * L * r)), by positivity, fun n hn w hw h => ?_⟩
  obtain ⟨v, hv, hvh⟩ := face_nonempty hn
  have hu := (edge_two hn).1
  have key : ∀ x : ℝ, R2 L r₀ ≤ x ∧ 0 ≤ x → c / 2 * Real.exp (-(4 * L * r)) -
      Real.exp (2 * r * |w.re|) * Real.exp (-(δ * x)) ≤ ‖DD μ V n (fun _ => 1) w‖ := by
    rintro x ⟨hx, hx0⟩
    have h1 := happ n hn (fun _ => 1) continuous_const 1 zero_le_one (by simp) (x : ℂ) w
      (by simpa using hx0)
    have hg := strip_good T hn (z := (x : ℂ)) (w := w) (by simpa using hx) hw h
    unfold Good at hg
    have h2 := (mr_lower hμ (hcw v hv) (reP (fr n x w))).trans hg
    have e1 : dot (reP (fr n x w)) v = x * hh V n + w.re * dot (tr n) v := by
      rw [reP_fr, dot_frame hu, (dot_rot hu _).1, (dot_rot hu _).2, hvh]; simp
    have e2 : -(4 * L * r) ≤ w.re * dot (tr n) v := by
      have a1 := (abs_dot_le (tr n) v).trans (mul_le_mul
        ((l1_tr n).le.trans (l1_unit hu).2) (atom_bdd H hμ hv) (l1_nonneg _) (by norm_num))
      have a2 : |w.re * dot (tr n) v| ≤ 2 * L * (2 * r) := by
        rw [abs_mul]; exact mul_le_mul hw a1 (abs_nonneg _) (by positivity)
      linarith [neg_abs_le (w.re * dot (tr n) v)]
    have h3 : c * Real.exp (-(4 * L * r)) ≤
        2 * ‖cexp (-(hh V n * (x : ℂ))) * MM μ (fr n x w)‖ := by
      rw [norm_mul, Complex.norm_exp]
      have e3 : (-(hh V n * (x : ℂ))).re = -(x * hh V n) := by simp [mul_comm]
      rw [e3]
      have h4 : c * Real.exp (-(4 * L * r)) ≤
          Real.exp (-(x * hh V n)) * (c * Real.exp (dot (reP (fr n x w)) v)) := by
        rw [e1, mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
        linarith
      have h5 := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (-(x * hh V n)))
      linarith
    have h6 : MM μ (fr n x w) = Mg μ (fun _ => ((1:ℝ) : ℂ)) (fr n x w) := by
      unfold MM; simp
    rw [h6] at h3
    have h7 := norm_sub_norm_le (cexp (-(hh V n * (x : ℂ))) *
      Mg μ (fun _ => ((1:ℝ) : ℂ)) (fr n x w)) (DD μ V n (fun _ => 1) w)
    have h8 : Real.exp (-(δ * (x : ℂ).re) + 2 * r * |w.re|) =
        Real.exp (2 * r * |w.re|) * Real.exp (-(δ * x)) := by
      rw [← Real.exp_add, Complex.ofReal_re]; ring_nf
    rw [one_mul, h8] at h1
    linarith
  have ht : Tendsto (fun x : ℝ => c / 2 * Real.exp (-(4 * L * r)) -
      Real.exp (2 * r * |w.re|) * Real.exp (-(δ * x))) atTop
      (𝓝 (c / 2 * Real.exp (-(4 * L * r)) - Real.exp (2 * r * |w.re|) * 0)) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)).const_mul _).const_sub _
  rw [mul_zero, sub_zero] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop (R2 L r₀), eventually_ge_atTop 0] with x h1 h2
    using key x ⟨h1, h2⟩

lemma DD_ne (H : Hull μ V) (T : Tube μ V L r₀) {n : ℝ × ℝ} (hn : n ∈ edges V) {w : ℂ}
    (hw : |w.re| ≤ 2 * L) (h : w.im = 0 ∨ L / 2 ≤ |w.re|) : DD μ V n (fun _ => 1) w ≠ 0 := by
  obtain ⟨c, hc, h1⟩ := DD_lower H T
  exact norm_pos_iff.mp (hc.trans_le (h1 n hn w hw h))

/-- `D` commutes with conjugation. -/
lemma DD_conj (n : ℝ × ℝ) (g : ℝ × ℝ → ℝ) (w : ℂ) :
    DD μ V n g (star w) = star (DD μ V n g w) := by
  unfold DD ES
  simp only [Complex.star_def, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]

/-- `D` has a zero in the upper half-plane. -/
lemma DD_exists_zero (H : Hull μ V) {n : ℝ × ℝ} (hn : n ∈ edges V) :
    ∃ w : ℂ, 0 < w.im ∧ DD μ V n (fun _ => 1) w = 0 := by
  classical
  obtain ⟨hu, v, hv, v', hv', hne, h1, h2⟩ := edge_two hn
  have hpos : ∀ x ∈ face V n, 0 < μ.real {x} * gw x * 1 := fun x hx => by
    have := H.atom x (Finset.mem_filter.mp hx).1
    have := gw_pos x
    positivity
  have hsl : dot (tr n) v ≠ dot (tr n) v' := fun h => hne (by
    rw [← rot_dot hu v, ← rot_dot hu v', dot_comm v n, dot_comm v (tr n), dot_comm v' n,
      dot_comm v' (tr n), h1, h2, h])
  obtain ⟨w, hw⟩ := ES_exists_zero (F := face V n) hpos (Finset.mem_filter.mpr ⟨hv, h1⟩)
    (Finset.mem_filter.mpr ⟨hv', h2⟩) hsl
  have hw' : DD μ V n (fun _ => 1) w = 0 := hw
  rcases lt_trichotomy w.im 0 with h | h | h
  · exact ⟨star w, by simpa using h, by rw [DD_conj, hw', star_zero]⟩
  · exfalso
    obtain ⟨L, r₀, hL, T⟩ := exists_tube H |w.re|
    exact DD_ne H T hn (by linarith [T.Lpos]) (Or.inl h) hw'
  · exact ⟨w, h, hw'⟩

end InfoTheory.PaperProofs.PolygonalGaussianSupport
