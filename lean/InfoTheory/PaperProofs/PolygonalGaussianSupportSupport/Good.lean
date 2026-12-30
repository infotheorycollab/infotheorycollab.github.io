import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.Hull

/-!
# Lower bounds for the moment transform

`Good μ z` says that `|M(z)|` is at least half of its absolute majorant `M(Re z)`.  At such points
the posterior mean and its first derivatives are bounded.  Good points are produced by vertex
dominance and, inside the tube of an edge, by the atoms on that edge.
-/

open Filter Topology Metric Set Complex MeasureTheory

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- Real part of a point of `ℂ²`. -/
def reP (z : ℂ × ℂ) : ℝ × ℝ := (z.1.re, z.2.re)
/-- Imaginary part of a point of `ℂ²`. -/
def imP (z : ℂ × ℂ) : ℝ × ℝ := (z.1.im, z.2.im)

/-- `M(Re z) ≤ 2 |M(z)|`. -/
def Good (μ : Measure (ℝ × ℝ)) (z : ℂ × ℂ) : Prop := Mr μ (reP z) ≤ 2 * ‖MM μ z‖

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {r : ℝ} {V : Finset (ℝ × ℝ)}

lemma Good.ne (hμ : Bdd μ r) {z : ℂ × ℂ} (h : Good μ z) : MM μ z ≠ 0 := fun h0 => by
  have := mr_pos hμ (reP z)
  unfold Good at h; rw [h0, norm_zero] at h; linarith

lemma good_rc (hμ : Bdd μ r) (y : ℝ × ℝ) : Good μ (rc y) := by
  unfold Good
  rw [mm_rc, Complex.norm_real, Real.norm_of_nonneg (mr_pos hμ y).le]
  have : reP (rc y) = y := by simp [reP, rc]
  rw [this]; linarith [mr_pos hμ y]

/-- Quotient of a weighted transform by `M`. -/
noncomputable def qq (μ : Measure (ℝ × ℝ)) (g : ℝ × ℝ → ℂ) (z : ℂ × ℂ) : ℂ := Mg μ g z / MM μ z

lemma qq_le (hμ : Bdd μ r) {z : ℂ × ℂ} (h : Good μ z) {g : ℝ × ℝ → ℂ} {C : ℝ}
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) (hC0 : 0 ≤ C) : ‖qq μ g z‖ ≤ 2 * C := by
  have h1 := norm_mg_le hμ hC z
  have h2 : 0 < ‖MM μ z‖ := norm_pos_iff.mpr (h.ne hμ)
  unfold Good reP at h
  rw [qq, norm_div, div_le_iff₀ h2]
  nlinarith

lemma bdd_nonneg (hμ : Bdd μ r) : 0 ≤ r := by
  obtain ⟨x, hx⟩ := hμ.exists
  exact (by positivity : 0 ≤ |x.1| + |x.2|).trans hx

lemma mg_deriv (hμ : Bdd μ r) {g : ℝ × ℝ → ℂ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) (z : ℂ × ℂ) :
    HasFDerivAt (Mg μ g) (row (Mg μ (fun x => x.1 * g x) z) (Mg μ (fun x => x.2 * g x) z)) z := by
  have h := lap_hasFDerivAt (mg_ok hμ hg hC) z
  have e1 : (fun x : ℝ × ℝ => (x.1 : ℂ) * (g x * gw x)) = fun x => x.1 * g x * gw x := by
    funext x; ring
  have e2 : (fun x : ℝ × ℝ => (x.2 : ℂ) * (g x * gw x)) = fun x => x.2 * g x * gw x := by
    funext x; ring
  rw [e1, e2] at h
  exact h

lemma mm_deriv (hμ : Bdd μ r) (z : ℂ × ℂ) :
    HasFDerivAt (MM μ) (row (Mg μ (fun x => x.1) z) (Mg μ (fun x => x.2) z)) z := by
  have h := mg_deriv hμ (g := fun _ => 1) continuous_const (C := 1) (by simp) z
  simp only [mul_one] at h
  exact h

lemma mm_differentiable (hμ : Bdd μ r) : Differentiable ℂ (MM μ) :=
  fun z => (mm_deriv hμ z).differentiableAt

lemma qq_deriv (hμ : Bdd μ r) {g : ℝ × ℝ → ℂ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) {z : ℂ × ℂ} (hz : MM μ z ≠ 0) :
    HasFDerivAt (qq μ g)
      (row (qq μ (fun x => x.1 * g x) z - qq μ g z * qq μ (fun x => x.1) z)
        (qq μ (fun x => x.2 * g x) z - qq μ g z * qq μ (fun x => x.2) z)) z := by
  have h1 := mg_deriv hμ hg hC z
  have h2 : HasFDerivAt (fun z => (MM μ z)⁻¹)
      (row (-(Mg μ (fun x => x.1) z) / MM μ z ^ 2) (-(Mg μ (fun x => x.2) z) / MM μ z ^ 2)) z := by
    have := (hasDerivAt_inv hz).comp_hasFDerivAt z (mm_deriv hμ z)
    refine this.congr_fderiv ?_
    rw [row_smul]; congr 1 <;> ring
  have h3 := h1.mul h2
  have e : qq μ g = fun z => Mg μ g z * (MM μ z)⁻¹ := by funext z; rw [qq, div_eq_mul_inv]
  rw [e]
  refine h3.congr_fderiv ?_
  rw [row_smul, row_smul, row_add]
  simp only [qq]
  congr 1 <;> field_simp <;> ring

lemma qq_contOn (hμ : Bdd μ r) {g : ℝ × ℝ → ℂ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) :
    ContinuousOn (qq μ g) {z | MM μ z ≠ 0} := fun _ hz =>
  (qq_deriv hμ hg hC hz).continuousAt.continuousWithinAt

/-- On a phase-coherent set carrying a dominant atom, the point is good. -/
lemma good_of_split (hμ : Bdd μ r) {F : Set (ℝ × ℝ)} (hF : MeasurableSet F) {v : ℝ × ℝ}
    (hv : v ∈ F) {c K θ : ℝ} (hc : c ≤ μ.real {v} * gw v) (hK : 3 * Real.exp (-K) ≤ c)
    {z : ℂ × ℂ} (hph : ∀ x ∈ F, dot (imP z) x = θ)
    (hE : ∀ᵐ x ∂μ, x ∉ F → dot (reP z) x ≤ dot (reP z) v - K) : Good μ z := by
  set y := reP z with hy
  set w : ℝ × ℝ → ℝ := fun x => gw x * Real.exp (y.1 * x.1 + y.2 * x.2) with hw
  have hwi : Integrable w μ := mr_integrable hμ y
  have hw0 : ∀ x, 0 ≤ w x := fun x => (mul_pos (gw_pos x) (Real.exp_pos _)).le
  have hi := (mg_ok hμ (g := fun _ => 1) continuous_const (C := 1) (by simp)).integrable z
  have hnorm : ∀ x : ℝ × ℝ, ‖1 * (gw x : ℂ) * cexp (z.1 * x.1 + z.2 * x.2)‖ = w x := fun x => by
    rw [norm_mul, one_mul, norm_lapExp, Complex.norm_real, Real.norm_of_nonneg (gw_pos x).le]
    rfl
  set A := ∫ x in F, w x ∂μ with hA
  set E := ∫ x in Fᶜ, w x ∂μ with hE'
  have hMr : Mr μ y = A + E := (integral_add_compl hF hwi).symm
  have hsplit := integral_add_compl hF hi
  have h1 : ∫ x in F, 1 * (gw x : ℂ) * cexp (z.1 * x.1 + z.2 * x.2) ∂μ = cexp (θ * I) * A := by
    rw [hA, ← integral_complex_ofReal, ← integral_const_mul]
    refine setIntegral_congr_fun hF fun x hx => ?_
    have hθ := hph x hx
    have e : z.1 * x.1 + z.2 * x.2 = ((y.1 * x.1 + y.2 * x.2 : ℝ) : ℂ) + θ * I := by
      rw [← hθ]
      apply Complex.ext <;> simp [hy, reP, imP, dot]
    show 1 * (gw x : ℂ) * cexp (z.1 * x.1 + z.2 * x.2) = cexp (θ * I) * ((w x : ℝ) : ℂ)
    rw [e, Complex.exp_add, hw]
    push_cast; ring
  have hA0 : 0 ≤ A := setIntegral_nonneg hF fun x _ => hw0 x
  have h2 : ‖∫ x in Fᶜ, 1 * (gw x : ℂ) * cexp (z.1 * x.1 + z.2 * x.2) ∂μ‖ ≤ E := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    exact setIntegral_congr_fun hF.compl fun x _ => hnorm x
  have h3 : A - E ≤ ‖MM μ z‖ := by
    have e : MM μ z = cexp (θ * I) * A +
        ∫ x in Fᶜ, 1 * (gw x : ℂ) * cexp (z.1 * x.1 + z.2 * x.2) ∂μ := by
      rw [← h1, hsplit]; rfl
    have h4 : ‖cexp (θ * I) * (A : ℂ)‖ = A := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hA0]
    have h5 := norm_sub_le_norm_add (cexp (θ * I) * (A : ℂ))
      (∫ x in Fᶜ, 1 * (gw x : ℂ) * cexp (z.1 * x.1 + z.2 * x.2) ∂μ)
    rw [h4] at h5; rw [e]; linarith
  have h6 : c * Real.exp (dot y v) ≤ A := by
    have a1 : ∫ x in ({v} : Set (ℝ × ℝ)), w x ∂μ ≤ A :=
      setIntegral_mono_set hwi.integrableOn (Eventually.of_forall hw0)
        (Eventually.of_forall (singleton_subset_iff.mpr hv))
    rw [integral_singleton, smul_eq_mul] at a1
    refine le_trans ?_ a1
    have : w v = gw v * Real.exp (dot y v) := rfl
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
  have h7 : E ≤ Real.exp (dot y v - K) := by
    have a1 : E ≤ ∫ _ in Fᶜ, Real.exp (dot y v - K) ∂μ := by
      refine setIntegral_mono_on_ae hwi.integrableOn (integrable_const _).integrableOn hF.compl ?_
      filter_upwards [hE] with x hx hxF
      calc w x ≤ 1 * Real.exp (y.1 * x.1 + y.2 * x.2) :=
            mul_le_mul_of_nonneg_right (gw_le_one x) (Real.exp_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact Real.exp_le_exp.mpr (hx hxF)
    refine a1.trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (Real.exp_nonneg _) measureReal_le_one
  have h8 : 3 * E ≤ A := by
    have : Real.exp (dot y v - K) = Real.exp (-K) * Real.exp (dot y v) := by
      rw [← Real.exp_add]; ring_nf
    rw [this] at h7
    nlinarith [Real.exp_pos (dot y v)]
  have : 0 ≤ E := setIntegral_nonneg hF.compl fun x _ => hw0 x
  unfold Good
  rw [← hy, hMr]; linarith

/-- Tube width, radius and dominance constants valid for the law. -/
structure Tube (μ : Measure (ℝ × ℝ)) (V : Finset (ℝ × ℝ)) (L r₀ : ℝ) : Prop where
  Lpos : 0 < L
  rpos : 0 < r₀
  far : ∀ z : ℂ × ℂ, r₀ ≤ l1 (reP z) →
    (∀ n ∈ edges V, |dot (reP z) (tr n)| < L / 2 → dot (reP z) n ≤ 0) → Good μ z
  edge : ∀ n ∈ edges V, ∀ z : ℂ × ℂ, r₀ ≤ dot (reP z) n → |dot (reP z) (tr n)| ≤ 2 * L →
    dot (imP z) (tr n) = 0 → Good μ z
  disj : ∀ n ∈ edges V, ∀ n' ∈ edges V, n ≠ n' → ∀ y, r₀ ≤ dot y n → |dot y (tr n)| ≤ 2 * L →
    r₀ ≤ dot y n' → |dot y (tr n')| ≤ 2 * L → False

lemma atom_bdd (H : Hull μ V) (hμ : Bdd μ r) {v : ℝ × ℝ} (hv : v ∈ V) : l1 v ≤ r := by
  have h := H.atom v hv
  by_contra hcon
  have : μ {v} = 0 := measure_mono_null (singleton_subset_iff.mpr (by
    show ¬ (|v.1| + |v.2| ≤ r); exact hcon)) hμ
  simp [Measure.real, this] at h

lemma measurableSet_line (n : ℝ × ℝ) (h : ℝ) : MeasurableSet {x : ℝ × ℝ | dot n x = h} :=
  (isClosed_eq (by unfold dot; fun_prop) continuous_const).measurableSet

/-- Existence of tubes; the width may be taken as large as desired. -/
theorem exists_tube (H : Hull μ V) (L₀ : ℝ) : ∃ L r₀, L₀ ≤ L ∧ Tube μ V L r₀ := by
  obtain ⟨r, hμ⟩ := H.bdd
  obtain ⟨c, hc, hcw⟩ := weight_pos H
  obtain ⟨K, hK0, hK⟩ : ∃ K ≥ 0, 3 * Real.exp (-K) ≤ c := by
    refine ⟨max 0 (Real.log (3 / c)), le_max_left _ _, ?_⟩
    have h1 : Real.exp (Real.log (3 / c)) ≤ Real.exp (max 0 (Real.log (3 / c))) :=
      Real.exp_le_exp.mpr (le_max_right _ _)
    rw [Real.exp_log (by positivity)] at h1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rwa [div_le_iff₀' hc] at h1
  obtain ⟨L1, hL1, r1, hr1⟩ := dichotomy H hK0
  obtain ⟨δ, hδ, hgap⟩ := edge_gap H
  set L := max (2 * L1) L₀ with hL
  have hLp : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨r2, hr2p, hr2⟩ := tubes_disjoint V (L := 2 * L) (by positivity)
  have hr0 := bdd_nonneg hμ
  refine ⟨L, max (max r1 r2) ((K + 2 * L * (2 * (2 * r))) / δ), le_max_right _ _, hLp,
    lt_max_of_lt_left (lt_max_of_lt_right hr2p), ?_, ?_, ?_⟩
  · intro z hz hno
    rcases hr1 (reP z) (((le_max_left _ _).trans (le_max_left _ _)).trans hz) with
      ⟨n, hn, h1, h2⟩ | ⟨v, hv, h⟩
    · exact absurd (hno n hn (h1.trans_le (by linarith [le_max_left (2 * L1) L₀])))
        (not_le.mpr h2)
    · refine good_of_split hμ (measurableSet_singleton v) (mem_singleton v) (hcw v hv) hK
        (θ := dot (imP z) v) (fun x hx => by rw [mem_singleton_iff.mp hx]) ?_
      filter_upwards [h] with x hx hxv using hx hxv
  · intro n hn z hz ht him
    obtain ⟨hu, v, hv, -, -, -, hvh, -⟩ := edge_two hn
    refine good_of_split hμ (measurableSet_line n (hh V n)) hvh (hcw v hv) hK
      (θ := dot (imP z) n * hh V n) (fun x hx => ?_) ?_
    · have : dot n x = hh V n := hx
      rw [dot_frame hu, him, this]; ring
    · filter_upwards [hgap n hn, hμ] with x hx hxr hxF
      have h1 : dot n x ≤ hh V n - δ := hx.resolve_left fun h => hxF h.2
      have h2 := dot_frame hu (reP z) (x - v)
      rw [dot_sub, dot_sub, hvh] at h2
      have h3 : |dot (reP z) (tr n) * dot (tr n) (x - v)| ≤ 2 * L * (2 * (2 * r)) := by
        rw [abs_mul]
        refine mul_le_mul ht ((abs_dot_le _ _).trans ?_) (abs_nonneg _) (by positivity)
        rw [l1_tr]
        have a1 : l1 (x - v) ≤ l1 x + l1 v := by
          unfold l1
          have := abs_sub x.1 v.1; have := abs_sub x.2 v.2
          simp only [Prod.fst_sub, Prod.snd_sub]; linarith
        have a2 := atom_bdd H hμ hv
        have a3 : l1 x ≤ r := hxr
        exact mul_le_mul (l1_unit hu).2 (by linarith) (l1_nonneg _) (by norm_num)
      have h4 := le_abs_self (dot (reP z) (tr n) * dot (tr n) (x - v))
      have h5 : (K + 2 * L * (2 * (2 * r))) / δ ≤ dot (reP z) n := (le_max_right _ _).trans hz
      rw [div_le_iff₀ hδ] at h5
      have h6 : 0 ≤ dot (reP z) n := by
        by_contra h; nlinarith [mul_nonneg (mul_nonneg zero_le_two hLp.le) hr0]
      nlinarith
  · intro n hn n' hn' hne y h1 h2 h3 h4
    have hle : r2 ≤ max (max r1 r2) ((K + 2 * L * (2 * (2 * r))) / δ) :=
      (le_max_right _ _).trans (le_max_left _ _)
    exact hr2 n hn n' hn' hne y (hle.trans h1) h2 (hle.trans h3) h4

end InfoTheory.PaperProofs.PolygonalGaussianSupport
