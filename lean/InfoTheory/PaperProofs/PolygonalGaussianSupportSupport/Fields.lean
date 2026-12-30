import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.ContourShift

/-!
# Smooth cutoffs and the algebra of plane fields
-/

open Filter Topology Metric Set Complex MeasureTheory

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- A twice continuously differentiable function of one variable, bounded with its derivatives. -/
structure S1 where
  f : ℝ → ℝ
  f' : ℝ → ℝ
  f'' : ℝ → ℝ
  c0 : Continuous f
  c1 : Continuous f'
  c2 : Continuous f''
  h1 : ∀ u, HasDerivAt f (f' u) u
  h2 : ∀ u, HasDerivAt f' (f'' u) u
  C : ℝ
  b0 : ∀ u, |f u| ≤ C
  b1 : ∀ u, |f' u| ≤ C
  b2 : ∀ u, |f'' u| ≤ C

lemma S1.C_nonneg (φ : S1) : 0 ≤ φ.C := (abs_nonneg _).trans (φ.b0 0)
lemma Fld.C_nonneg (A : Fld) : 0 ≤ A.C := (abs_nonneg _).trans (A.bf 0)

namespace Fld

def const (a : ℝ) : Fld where
  f _ := a
  fx _ := 0
  fy _ := 0
  fxy _ := 0
  cf := continuous_const
  cx := continuous_const
  cy := continuous_const
  cxy := continuous_const
  hx a' b := hasDerivAt_const _ _
  hy a' b := hasDerivAt_const _ _
  hxy a' b := hasDerivAt_const _ _
  hyx a' b := hasDerivAt_const _ _
  C := |a|
  bf _ := le_rfl
  bx _ := by simp
  by' _ := by simp
  bxy _ := by simp

def add (A B : Fld) : Fld where
  f y := A.f y + B.f y
  fx y := A.fx y + B.fx y
  fy y := A.fy y + B.fy y
  fxy y := A.fxy y + B.fxy y
  cf := A.cf.add B.cf
  cx := A.cx.add B.cx
  cy := A.cy.add B.cy
  cxy := A.cxy.add B.cxy
  hx a b := (A.hx a b).add (B.hx a b)
  hy a b := (A.hy a b).add (B.hy a b)
  hxy a b := (A.hxy a b).add (B.hxy a b)
  hyx a b := (A.hyx a b).add (B.hyx a b)
  C := A.C + B.C
  bf y := (abs_add_le _ _).trans (add_le_add (A.bf y) (B.bf y))
  bx y := (abs_add_le _ _).trans (add_le_add (A.bx y) (B.bx y))
  by' y := (abs_add_le _ _).trans (add_le_add (A.by' y) (B.by' y))
  bxy y := (abs_add_le _ _).trans (add_le_add (A.bxy y) (B.bxy y))

lemma abs_mul_le' {a b C D : ℝ} (h1 : |a| ≤ C) (h2 : |b| ≤ D) : |a * b| ≤ C * D := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

def mul (A B : Fld) : Fld where
  f y := A.f y * B.f y
  fx y := A.fx y * B.f y + A.f y * B.fx y
  fy y := A.fy y * B.f y + A.f y * B.fy y
  fxy y := (A.fxy y * B.f y + A.fx y * B.fy y) + (A.fy y * B.fx y + A.f y * B.fxy y)
  cf := A.cf.mul B.cf
  cx := (A.cx.mul B.cf).add (A.cf.mul B.cx)
  cy := (A.cy.mul B.cf).add (A.cf.mul B.cy)
  cxy := ((A.cxy.mul B.cf).add (A.cx.mul B.cy)).add ((A.cy.mul B.cx).add (A.cf.mul B.cxy))
  hx a b := (A.hx a b).mul (B.hx a b)
  hy a b := (A.hy a b).mul (B.hy a b)
  hxy a b := ((A.hxy a b).mul (B.hy a b)).add ((A.hy a b).mul (B.hxy a b))
  hyx a b := (((A.hyx a b).mul (B.hx a b)).add ((A.hx a b).mul (B.hyx a b))).congr_deriv
    (by ring)
  C := 4 * (A.C * B.C)
  bf y := (abs_mul_le' (A.bf y) (B.bf y)).trans
    (by nlinarith [mul_nonneg A.C_nonneg B.C_nonneg])
  bx y := ((abs_add_le _ _).trans (add_le_add (abs_mul_le' (A.bx y) (B.bf y))
    (abs_mul_le' (A.bf y) (B.bx y)))).trans (by nlinarith [mul_nonneg A.C_nonneg B.C_nonneg])
  by' y := ((abs_add_le _ _).trans (add_le_add (abs_mul_le' (A.by' y) (B.bf y))
    (abs_mul_le' (A.bf y) (B.by' y)))).trans (by nlinarith [mul_nonneg A.C_nonneg B.C_nonneg])
  bxy y := ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (abs_mul_le' (A.bxy y) (B.bf y))
      (abs_mul_le' (A.bx y) (B.by' y))))
    ((abs_add_le _ _).trans (add_le_add (abs_mul_le' (A.by' y) (B.bx y))
      (abs_mul_le' (A.bf y) (B.bxy y)))))).trans (by linarith)

/-- Finite sums of fields. -/
def fsum {ι : Type*} (s : Finset ι) (A : ι → Fld) : Fld where
  f y := ∑ i ∈ s, (A i).f y
  fx y := ∑ i ∈ s, (A i).fx y
  fy y := ∑ i ∈ s, (A i).fy y
  fxy y := ∑ i ∈ s, (A i).fxy y
  cf := continuous_finsetSum _ fun i _ => (A i).cf
  cx := continuous_finsetSum _ fun i _ => (A i).cx
  cy := continuous_finsetSum _ fun i _ => (A i).cy
  cxy := continuous_finsetSum _ fun i _ => (A i).cxy
  hx a b := HasDerivAt.fun_sum fun i _ => (A i).hx a b
  hy a b := HasDerivAt.fun_sum fun i _ => (A i).hy a b
  hxy a b := HasDerivAt.fun_sum fun i _ => (A i).hxy a b
  hyx a b := HasDerivAt.fun_sum fun i _ => (A i).hyx a b
  C := ∑ i ∈ s, (A i).C
  bf y := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (A i).bf y)
  bx y := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (A i).bx y)
  by' y := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (A i).by' y)
  bxy y := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (A i).bxy y)

/-- A one-variable function of the linear form `n · y`, for a unit vector `n`. -/
def ridge (φ : S1) (n : ℝ × ℝ) (hn : IsUnitV n) : Fld where
  f y := φ.f (n.1 * y.1 + n.2 * y.2)
  fx y := φ.f' (n.1 * y.1 + n.2 * y.2) * n.1
  fy y := φ.f' (n.1 * y.1 + n.2 * y.2) * n.2
  fxy y := φ.f'' (n.1 * y.1 + n.2 * y.2) * n.2 * n.1
  cf := φ.c0.comp (by fun_prop)
  cx := (φ.c1.comp (by fun_prop)).mul_const _
  cy := (φ.c1.comp (by fun_prop)).mul_const _
  cxy := ((φ.c2.comp (by fun_prop)).mul_const _).mul_const _
  hx a b := by
    have h : HasDerivAt (fun u => n.1 * u + n.2 * b) n.1 a := by
      simpa using ((hasDerivAt_id a).const_mul n.1).add_const (n.2 * b)
    exact (φ.h1 _).comp a h
  hy a b := by
    have h : HasDerivAt (fun u => n.1 * a + n.2 * u) n.2 b := by
      simpa using ((hasDerivAt_id b).const_mul n.2).const_add (n.1 * a)
    exact (φ.h1 _).comp b h
  hxy a b := by
    have h : HasDerivAt (fun u => n.1 * a + n.2 * u) n.2 b := by
      simpa using ((hasDerivAt_id b).const_mul n.2).const_add (n.1 * a)
    exact ((φ.h2 _).comp b h).mul_const _
  hyx a b := by
    have h : HasDerivAt (fun u => n.1 * u + n.2 * b) n.1 a := by
      simpa using ((hasDerivAt_id a).const_mul n.1).add_const (n.2 * b)
    exact (((φ.h2 _).comp a h).mul_const n.2).congr_deriv (by ring)
  C := φ.C
  bf _ := φ.b0 _
  bx y := by
    have h1 : |n.1| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; unfold IsUnitV at hn; nlinarith [sq_nonneg n.2]
    simpa using abs_mul_le' (φ.b1 (n.1 * y.1 + n.2 * y.2)) h1
  by' y := by
    have h1 : |n.2| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; unfold IsUnitV at hn; nlinarith [sq_nonneg n.1]
    simpa using abs_mul_le' (φ.b1 (n.1 * y.1 + n.2 * y.2)) h1
  bxy y := by
    have h1 : |n.1| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; unfold IsUnitV at hn; nlinarith [sq_nonneg n.2]
    have h2 : |n.2| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; unfold IsUnitV at hn; nlinarith [sq_nonneg n.1]
    simpa using abs_mul_le' (abs_mul_le' (φ.b2 (n.1 * y.1 + n.2 * y.2)) h2) h1

end Fld

/-! ### One-variable cutoffs -/

lemma bounded_of_locConst {g : ℝ → ℝ} (hg : Continuous g) {a : ℝ}
    (h : ∀ u, a < |u| → g u = 0) : ∃ C, ∀ u, |g u| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -a) (b := a)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, fun u => ?_⟩
  by_cases hu : |u| ≤ a
  · exact (hC u (abs_le.mp hu)).trans (le_max_left _ _)
  · rw [h u (not_le.mp hu)]; simp

/-- A smooth function, constant on each side far from the origin, is an `S1`. -/
lemma exists_S1 {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {a : ℝ}
    (h1 : ∀ u, a < |u| → deriv g u = 0) {K : ℝ} (hK : ∀ u, |g u| ≤ K) :
    ∃ φ : S1, φ.f = g ∧ φ.f' = deriv g := by
  have hg1 : ContDiff ℝ 2 (deriv g) :=
    (contDiff_succ_iff_deriv.mp (hg.of_le (by norm_num) : ContDiff ℝ (2 + 1) g)).2.2
  have hg2 : ContDiff ℝ 1 (deriv (deriv g)) :=
    (contDiff_succ_iff_deriv.mp (hg1.of_le (by norm_num) : ContDiff ℝ (1 + 1) (deriv g))).2.2
  have h2 : ∀ u, a < |u| → deriv (deriv g) u = 0 := fun u hu => by
    have : deriv g =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with w hw
      exact h1 w hw
    rw [this.deriv_eq]; simp
  obtain ⟨C1, hC1⟩ := bounded_of_locConst hg1.continuous h1
  obtain ⟨C2, hC2⟩ := bounded_of_locConst hg2.continuous h2
  exact ⟨{ f := g, f' := deriv g, f'' := deriv (deriv g), c0 := hg.continuous,
           c1 := hg1.continuous, c2 := hg2.continuous,
           h1 := fun u => (hg.differentiable (by norm_num) u).hasDerivAt,
           h2 := fun u => (hg1.differentiable (by norm_num) u).hasDerivAt,
           C := max K (max C1 C2),
           b0 := fun u => (hK u).trans (le_max_left _ _),
           b1 := fun u => (hC1 u).trans ((le_max_left _ _).trans (le_max_right _ _)),
           b2 := fun u => (hC2 u).trans ((le_max_right _ _).trans (le_max_right _ _)) }, rfl, rfl⟩

lemma deriv_zero_of_eq_on {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {c : ℝ}
    (h : ∀ u ∈ U, g u = c) {u : ℝ} (hu : u ∈ U) : deriv g u = 0 := by
  have : g =ᶠ[𝓝 u] fun _ => c := by filter_upwards [hU.mem_nhds hu] with w hw using h w hw
  rw [this.deriv_eq]; simp

/-- A step: `0` for `u ≤ a`, `1` for `u ≥ a + 1`. -/
lemma exists_step (a : ℝ) : ∃ φ : S1, (∀ u, 0 ≤ φ.f u ∧ φ.f u ≤ 1) ∧ (∀ u ≤ a, φ.f u = 0) ∧
    (∀ u, a + 1 ≤ u → φ.f u = 1) ∧ (∀ u < a, φ.f' u = 0) ∧ (∀ u, a + 1 < u → φ.f' u = 0) := by
  set g : ℝ → ℝ := fun u => Real.smoothTransition (u - a) with hg
  have hs : ContDiff ℝ 3 g := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h0 : ∀ u ≤ a, g u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos (by linarith)
  have h1 : ∀ u, a + 1 ≤ u → g u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have d0 : ∀ u < a, deriv g u = 0 := fun u hu =>
    deriv_zero_of_eq_on isOpen_Iio (fun w (hw : w < a) => h0 w hw.le) hu
  have d1 : ∀ u, a + 1 < u → deriv g u = 0 := fun u hu =>
    deriv_zero_of_eq_on isOpen_Ioi (fun w (hw : a + 1 < w) => h1 w hw.le) hu
  have hb : ∀ u, 0 ≤ g u ∧ g u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨φ, e1, e2⟩ := exists_S1 hs (a := |a| + 1) (fun u hu => by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h] at hu; exact d1 u (by linarith [le_abs_self a])
    · rw [abs_of_nonpos h] at hu; exact d0 u (by linarith [neg_abs_le a])) (K := 1)
    fun u => by rw [abs_of_nonneg (hb u).1]; exact (hb u).2
  exact ⟨φ, by rw [e1]; exact hb, by rw [e1]; exact h0, by rw [e1]; exact h1,
    by rw [e2]; exact d0, by rw [e2]; exact d1⟩

/-- An even plateau: `1` for `|u| ≤ a`, `0` for `|u| ≥ b`. -/
lemma exists_plateau {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ φ : S1,
    (∀ u, 0 ≤ φ.f u ∧ φ.f u ≤ 1) ∧ (∀ u, |u| ≤ a → φ.f u = 1) ∧ (∀ u, b ≤ |u| → φ.f u = 0) ∧
    (∀ u, |u| < a → φ.f' u = 0) ∧ (∀ u, b < |u| → φ.f' u = 0) := by
  have hd : 0 < b ^ 2 - a ^ 2 := by nlinarith
  set g : ℝ → ℝ := fun u => Real.smoothTransition ((b ^ 2 - u ^ 2) / (b ^ 2 - a ^ 2)) with hg
  have hs : ContDiff ℝ 3 g := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h1 : ∀ u, |u| ≤ a → g u = 1 := fun u hu => by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ hd]
    have := sq_le_sq' (by linarith [neg_abs_le u]) ((le_abs_self u).trans hu)
    linarith
  have h0 : ∀ u, b ≤ |u| → g u = 0 := fun u hu => by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hd.le)
    have hb0 : 0 ≤ b := ha.le.trans hab.le
    have : b ^ 2 ≤ |u| ^ 2 := by gcongr
    rw [sq_abs] at this; linarith
  have d1 : ∀ u, |u| < a → deriv g u = 0 := fun u hu =>
    deriv_zero_of_eq_on (isOpen_lt continuous_abs continuous_const)
      (fun w (hw : |w| < a) => h1 w hw.le) hu
  have d0 : ∀ u, b < |u| → deriv g u = 0 := fun u hu =>
    deriv_zero_of_eq_on (isOpen_lt continuous_const continuous_abs)
      (fun w (hw : b < |w|) => h0 w hw.le) hu
  have hb : ∀ u, 0 ≤ g u ∧ g u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨φ, e1, e2⟩ := exists_S1 hs (a := b) d0 (K := 1)
    fun u => by rw [abs_of_nonneg (hb u).1]; exact (hb u).2
  exact ⟨φ, by rw [e1]; exact hb, by rw [e1]; exact h1, by rw [e1]; exact h0,
    by rw [e2]; exact d1, by rw [e2]; exact d0⟩

end InfoTheory.PaperProofs.PolygonalGaussianSupport
