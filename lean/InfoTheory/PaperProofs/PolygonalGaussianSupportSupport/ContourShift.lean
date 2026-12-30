import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.Moment

/-!
# Shifting the integration plane in `ℂ²`

If `f` is holomorphic near the homotopy `y ↦ y + iλΦ(y)`, `0 ≤ λ ≤ 1`, and is dominated there
together with its first derivatives by an integrable function of `y`, then
`∫ f(y + iΦ(y)) det(I + iDΦ(y)) dy = ∫ f(y) dy`.  The derivative in `λ` of the integrand is a
divergence, whose integral over the plane is zero.
-/

open Filter Topology Metric Set Complex MeasureTheory

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- Continuous and bounded on a set. -/
def BC {X : Type*} [TopologicalSpace X] (S : Set X) (c : X → ℂ) : Prop :=
  ContinuousOn c S ∧ ∃ K, ∀ x ∈ S, ‖c x‖ ≤ K

section BC
variable {X : Type*} [TopologicalSpace X] {S : Set X} {c d : X → ℂ}

lemma BC.const (a : ℂ) : BC S fun _ => a := ⟨continuousOn_const, ‖a‖, fun _ _ => le_rfl⟩
lemma BC.add (hc : BC S c) (hd : BC S d) : BC S fun x => c x + d x := by
  obtain ⟨h1, K, hK⟩ := hc; obtain ⟨h2, L, hL⟩ := hd
  exact ⟨h1.add h2, K + L, fun x hx => (norm_add_le _ _).trans (add_le_add (hK x hx) (hL x hx))⟩
lemma BC.mul (hc : BC S c) (hd : BC S d) : BC S fun x => c x * d x := by
  obtain ⟨h1, K, hK⟩ := hc; obtain ⟨h2, L, hL⟩ := hd
  refine ⟨h1.mul h2, K * L, fun x hx => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hK x hx) (hL x hx) (norm_nonneg _) ((norm_nonneg _).trans (hK x hx))
lemma BC.sub (hc : BC S c) (hd : BC S d) : BC S fun x => c x - d x := by
  have := hc.add ((BC.const (-1)).mul hd)
  refine ⟨hc.1.sub hd.1, ?_⟩
  obtain ⟨-, K, hK⟩ := this
  exact ⟨K, fun x hx => by simpa [sub_eq_add_neg] using hK x hx⟩
lemma BC.comp {Y : Type*} [TopologicalSpace Y] {T : Set Y} (hc : BC S c) {φ : Y → X}
    (hφ : Continuous φ) (hm : ∀ y ∈ T, φ y ∈ S) : BC T fun y => c (φ y) :=
  ⟨hc.1.comp hφ.continuousOn hm, hc.2.imp fun _ hK y hy => hK _ (hm y hy)⟩

lemma BC.int [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {ν : Measure X} (hS : MeasurableSet S) (hc : BC S c) {g : X → ℂ} (hg : ContinuousOn g S)
    {bd : X → ℝ} (hbd : IntegrableOn bd S ν) (h : ∀ x ∈ S, ‖g x‖ ≤ bd x) :
    IntegrableOn (fun x => g x * c x) S ν := by
  obtain ⟨h1, K, hK⟩ := hc
  refine (hbd.mul_const K).mono' ((hg.mul h1).aestronglyMeasurable hS) ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [norm_mul]
  exact mul_le_mul (h x hx) (hK x hx) (norm_nonneg _) ((norm_nonneg _).trans (h x hx))
end BC

/-- A real function on the plane with bounded continuous first partial derivatives and a bounded
continuous mixed second derivative. -/
structure Fld where
  f : ℝ × ℝ → ℝ
  fx : ℝ × ℝ → ℝ
  fy : ℝ × ℝ → ℝ
  fxy : ℝ × ℝ → ℝ
  cf : Continuous f
  cx : Continuous fx
  cy : Continuous fy
  cxy : Continuous fxy
  hx : ∀ a b, HasDerivAt (fun u => f (u, b)) (fx (a, b)) a
  hy : ∀ a b, HasDerivAt (fun u => f (a, u)) (fy (a, b)) b
  hxy : ∀ a b, HasDerivAt (fun u => fx (a, u)) (fxy (a, b)) b
  hyx : ∀ a b, HasDerivAt (fun u => fy (u, b)) (fxy (a, b)) a
  C : ℝ
  bf : ∀ y, |f y| ≤ C
  bx : ∀ y, |fx y| ≤ C
  by' : ∀ y, |fy y| ≤ C
  bxy : ∀ y, |fxy y| ≤ C

/-- The homotopy `y + iλΦ(y)`. -/
def zz (A B : Fld) (l : ℝ) (y : ℝ × ℝ) : ℂ × ℂ := (y.1 + I * l * A.f y, y.2 + I * l * B.f y)

/-- The Jacobian `det(I + iλDΦ)`. -/
def jac (A B : Fld) (l : ℝ) (y : ℝ × ℝ) : ℂ :=
  (1 + I * l * A.fx y) * (1 + I * l * B.fy y) - (I * l * A.fy y) * (I * l * B.fx y)

lemma integral_dx_zero {P Px : ℝ × ℝ → ℂ}
    (hd : ∀ a b, HasDerivAt (fun u : ℝ => P (u, b)) (Px (a, b)) a) (hP : Integrable P)
    (hPx : Integrable Px) : ∫ y, Px y = 0 := by
  rw [Measure.volume_eq_prod] at hP hPx ⊢
  rw [integral_prod_symm _ hPx]
  have : ∀ᵐ b : ℝ, ∫ a, Px (a, b) = 0 := by
    filter_upwards [hP.prod_left_ae, hPx.prod_left_ae] with b h1 h2
    exact integral_eq_zero_of_hasDerivAt_of_integrable (fun a => hd a b) h2 h1
  rw [integral_congr_ae this]; simp

lemma integral_dy_zero {P Py : ℝ × ℝ → ℂ}
    (hd : ∀ a b, HasDerivAt (fun u : ℝ => P (a, u)) (Py (a, b)) b) (hP : Integrable P)
    (hPy : Integrable Py) : ∫ y, Py y = 0 := by
  rw [Measure.volume_eq_prod] at hP hPy ⊢
  rw [integral_prod _ hPy]
  have : ∀ᵐ a : ℝ, ∫ b, Py (a, b) = 0 := by
    filter_upwards [hP.prod_right_ae, hPy.prod_right_ae] with a h1 h2
    exact integral_eq_zero_of_hasDerivAt_of_integrable (fun b => hd a b) h2 h1
  rw [integral_congr_ae this]; simp

/-- Chain rule along a real curve in `ℂ²`. -/
lemma curve_deriv {f : ℂ × ℂ → ℂ} {a b : ℂ} {p q : ℝ → ℂ} {p' q' : ℂ} {u : ℝ}
    (hf : HasFDerivAt f (row a b) (p u, q u)) (hp : HasDerivAt p p' u) (hq : HasDerivAt q q' u) :
    HasDerivAt (fun v => f (p v, q v)) (a * p' + b * q') u := by
  have h1 : HasFDerivAt f ((row a b).restrictScalars ℝ) (p u, q u) := hf.restrictScalars ℝ
  have h2 : HasDerivAt (fun v => (p v, q v)) (p', q') u := hp.prodMk hq
  have h3 := h1.comp_hasDerivAt u h2
  exact h3.congr_deriv (by simp)

section shift
variable (A B : Fld)

/-- first flux -/
def flP (l : ℝ) (y : ℝ × ℝ) : ℂ :=
  I * (A.f y * (1 + I * l * B.fy y) - I * l * A.fy y * B.f y)
/-- second flux -/
def flQ (l : ℝ) (y : ℝ × ℝ) : ℂ :=
  I * (B.f y * (1 + I * l * A.fx y) - I * l * B.fx y * A.f y)
def flPx (l : ℝ) (y : ℝ × ℝ) : ℂ :=
  I * (A.fx y * (1 + I * l * B.fy y) + A.f y * (I * l * B.fxy y) -
    (I * l * A.fxy y * B.f y + I * l * A.fy y * B.fx y))
def flQy (l : ℝ) (y : ℝ × ℝ) : ℂ :=
  I * (B.fy y * (1 + I * l * A.fx y) + B.f y * (I * l * A.fxy y) -
    (I * l * B.fxy y * A.f y + I * l * B.fx y * A.fy y))
def jacL (l : ℝ) (y : ℝ × ℝ) : ℂ :=
  I * A.fx y * (1 + I * l * B.fy y) + (1 + I * l * A.fx y) * (I * B.fy y) +
    2 * l * A.fy y * B.fx y

lemma ofReal_deriv {φ : ℝ → ℝ} {φ' u : ℝ} (h : HasDerivAt φ φ' u) :
    HasDerivAt (fun v => (φ v : ℂ)) (φ' : ℂ) u := h.ofReal_comp

lemma flP_dx (l a b : ℝ) : HasDerivAt (fun u => flP A B l (u, b)) (flPx A B l (a, b)) a := by
  have h1 := ofReal_deriv (A.hx a b)
  have h2 := ofReal_deriv (B.hyx a b)
  have h3 := ofReal_deriv (A.hyx a b)
  have h4 := ofReal_deriv (B.hx a b)
  have := ((h1.mul ((h2.const_mul (I * l)).const_add 1)).sub
    ((h3.const_mul (I * l)).mul h4)).const_mul I
  exact this

lemma flQ_dy (l a b : ℝ) : HasDerivAt (fun u => flQ A B l (a, u)) (flQy A B l (a, b)) b := by
  have h1 := ofReal_deriv (B.hy a b)
  have h2 := ofReal_deriv (A.hxy a b)
  have h3 := ofReal_deriv (B.hxy a b)
  have h4 := ofReal_deriv (A.hy a b)
  have := ((h1.mul ((h2.const_mul (I * l)).const_add 1)).sub
    ((h3.const_mul (I * l)).mul h4)).const_mul I
  exact this

lemma jac_dl (l : ℝ) (y : ℝ × ℝ) : HasDerivAt (fun l => jac A B l y) (jacL A B l y) l := by
  have hl : HasDerivAt (fun l : ℝ => I * (l : ℂ)) (I * 1) l :=
    (ofReal_deriv (hasDerivAt_id l)).const_mul I
  have h1 := ((hl.mul_const (A.fx y : ℂ)).const_add 1).mul
    ((hl.mul_const (B.fy y : ℂ)).const_add 1)
  have h2 := (hl.mul_const (A.fy y : ℂ)).mul (hl.mul_const (B.fx y : ℂ))
  refine (h1.sub h2).congr_deriv ?_
  unfold jacL
  linear_combination (-(2 * l * A.fy y * B.fx y) : ℂ) * I_sq

/-- The unit parameter interval times the plane. -/
def slab : Set (ℝ × (ℝ × ℝ)) := Icc 0 1 ×ˢ univ

lemma bc_l : BC slab fun p => (p.1 : ℂ) := by
  refine ⟨(Complex.continuous_ofReal.comp continuous_fst).continuousOn, 1, fun p hp => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hp.1.1], hp.1.2⟩

lemma bc_fld {φ : ℝ × ℝ → ℝ} (h : Continuous φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) :
    BC slab fun p => (φ p.2 : ℂ) :=
  ⟨(Complex.continuous_ofReal.comp (h.comp continuous_snd)).continuousOn, C, fun p _ => by
    rw [Complex.norm_real]; exact hC _⟩

variable {A B}

lemma bc_all : BC slab (fun p => jac A B p.1 p.2) ∧ BC slab (fun p => jacL A B p.1 p.2) ∧
    BC slab (fun p => flP A B p.1 p.2) ∧ BC slab (fun p => flQ A B p.1 p.2) ∧
    BC slab (fun p => flPx A B p.1 p.2) ∧ BC slab (fun p => flQy A B p.1 p.2) := by
  have a := bc_fld A.cf A.bf
  have ax := bc_fld A.cx A.bx
  have ay := bc_fld A.cy A.by'
  have axy := bc_fld A.cxy A.bxy
  have b := bc_fld B.cf B.bf
  have bx := bc_fld B.cx B.bx
  have bY := bc_fld B.cy B.by'
  have bxy := bc_fld B.cxy B.bxy
  have il := (BC.const (S := slab) I).mul bc_l
  have o := BC.const (S := slab) 1
  have i := BC.const (S := slab) I
  have t := (BC.const (S := slab) 2).mul bc_l
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((o.add (il.mul ax)).mul (o.add (il.mul bY))).sub ((il.mul ay).mul (il.mul bx))
  · exact (((i.mul ax).mul (o.add (il.mul bY))).add
      ((o.add (il.mul ax)).mul (i.mul bY))).add ((t.mul ay).mul bx)
  · exact i.mul ((a.mul (o.add (il.mul bY))).sub ((il.mul ay).mul b))
  · exact i.mul ((b.mul (o.add (il.mul ax))).sub ((il.mul bx).mul a))
  · exact i.mul (((ax.mul (o.add (il.mul bY))).add (a.mul (il.mul bxy))).sub
      (((il.mul axy).mul b).add ((il.mul ay).mul bx)))
  · exact i.mul (((bY.mul (o.add (il.mul ax))).add (b.mul (il.mul axy))).sub
      (((il.mul bxy).mul a).add ((il.mul bx).mul ay)))

lemma continuous_zz : Continuous fun p : ℝ × (ℝ × ℝ) => zz A B p.1 p.2 := by
  have h1 := A.cf
  have h2 := B.cf
  unfold zz; fun_prop

lemma measurable_slab : MeasurableSet slab := measurableSet_Icc.prod MeasurableSet.univ

/-- Hypotheses of the shift: holomorphy near the homotopy and domination. -/
structure ShiftData (A B : Fld) (f f1 f2 : ℂ × ℂ → ℂ) (Ω : Set (ℂ × ℂ)) (bd : ℝ × ℝ → ℝ) :
    Prop where
  mem : ∀ l ∈ Icc (0:ℝ) 1, ∀ y, zz A B l y ∈ Ω
  der : ∀ z ∈ Ω, HasFDerivAt f (row (f1 z) (f2 z)) z
  c1 : ContinuousOn f1 Ω
  c2 : ContinuousOn f2 Ω
  int : Integrable bd
  b0 : ∀ l ∈ Icc (0:ℝ) 1, ∀ y, ‖f (zz A B l y)‖ ≤ bd y
  b1 : ∀ l ∈ Icc (0:ℝ) 1, ∀ y, ‖f1 (zz A B l y)‖ ≤ bd y
  b2 : ∀ l ∈ Icc (0:ℝ) 1, ∀ y, ‖f2 (zz A B l y)‖ ≤ bd y

variable {f f1 f2 : ℂ × ℂ → ℂ} {Ω : Set (ℂ × ℂ)} {bd : ℝ × ℝ → ℝ}

lemma ShiftData.c0 (h : ShiftData A B f f1 f2 Ω bd) : ContinuousOn f Ω :=
  fun z hz => (h.der z hz).continuousAt.continuousWithinAt

lemma slab_int {g : ℂ × ℂ → ℂ} (h : ShiftData A B f f1 f2 Ω bd) (hg : ContinuousOn g Ω)
    (hb : ∀ l ∈ Icc (0:ℝ) 1, ∀ y, ‖g (zz A B l y)‖ ≤ bd y) {c : ℝ × (ℝ × ℝ) → ℂ}
    (hc : BC slab c) : IntegrableOn (fun p => g (zz A B p.1 p.2) * c p) slab := by
  refine hc.int measurable_slab (bd := fun p => bd p.2)
    (hg.comp continuous_zz.continuousOn fun p hp => h.mem _ hp.1 _) ?_ fun p hp => hb _ hp.1 _
  have : (volume : Measure (ℝ × (ℝ × ℝ))).restrict slab =
      (volume.restrict (Icc 0 1)).prod volume := by
    rw [slab, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [IntegrableOn, this]
  exact h.int.comp_snd _

lemma slice_int {g : ℂ × ℂ → ℂ} (h : ShiftData A B f f1 f2 Ω bd) (hg : ContinuousOn g Ω)
    (hb : ∀ l ∈ Icc (0:ℝ) 1, ∀ y, ‖g (zz A B l y)‖ ≤ bd y) {c : ℝ × (ℝ × ℝ) → ℂ}
    (hc : BC slab c) {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) :
    Integrable (fun y => g (zz A B l y) * c (l, y)) := by
  have hφ : Continuous fun y : ℝ × ℝ => (l, y) := by fun_prop
  have h1 : BC (univ : Set (ℝ × ℝ)) fun y => c (l, y) :=
    hc.comp hφ fun y _ => ⟨hl, mem_univ _⟩
  have h2 : ContinuousOn (fun y => g (zz A B l y)) univ :=
    hg.comp (continuous_zz.comp hφ).continuousOn fun y _ => h.mem l hl y
  exact integrableOn_univ.mp
    (h1.int MeasurableSet.univ h2 (integrableOn_univ.mpr h.int) fun y _ => hb l hl y)

/-- The `λ` derivative of the integrand. -/
def dW (A B : Fld) (f f1 f2 : ℂ × ℂ → ℂ) (p : ℝ × (ℝ × ℝ)) : ℂ :=
  f1 (zz A B p.1 p.2) * (I * A.f p.2 * jac A B p.1 p.2) +
    f2 (zz A B p.1 p.2) * (I * B.f p.2 * jac A B p.1 p.2) +
    f (zz A B p.1 p.2) * jacL A B p.1 p.2

lemma bc_dW1 : BC slab fun p => I * A.f p.2 * jac A B p.1 p.2 :=
  ((BC.const I).mul (bc_fld A.cf A.bf)).mul bc_all.1
lemma bc_dW2 : BC slab fun p => I * B.f p.2 * jac A B p.1 p.2 :=
  ((BC.const I).mul (bc_fld B.cf B.bf)).mul bc_all.1

lemma dW_int (h : ShiftData A B f f1 f2 Ω bd) : IntegrableOn (dW A B f f1 f2) slab :=
  ((slab_int h h.c1 h.b1 bc_dW1).add (slab_int h h.c2 h.b2 bc_dW2)).add
    (slab_int h h.c0 h.b0 bc_all.2.1)

lemma dW_contOn (h : ShiftData A B f f1 f2 Ω bd) : ContinuousOn (dW A B f f1 f2) slab := by
  have hz : ∀ {g : ℂ × ℂ → ℂ}, ContinuousOn g Ω →
      ContinuousOn (fun p : ℝ × (ℝ × ℝ) => g (zz A B p.1 p.2)) slab := fun hg =>
    hg.comp continuous_zz.continuousOn fun p hp => h.mem _ hp.1 _
  exact (((hz h.c1).mul bc_dW1.1).add ((hz h.c2).mul bc_dW2.1)).add ((hz h.c0).mul bc_all.2.1.1)

lemma dl_deriv (h : ShiftData A B f f1 f2 Ω bd) {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (y : ℝ × ℝ) :
    HasDerivAt (fun l => f (zz A B l y) * jac A B l y) (dW A B f f1 f2 (l, y)) l := by
  have hl' : HasDerivAt (fun l : ℝ => I * (l : ℂ)) (I * 1) l :=
    (ofReal_deriv (hasDerivAt_id l)).const_mul I
  have h1 := (hl'.mul_const (A.f y : ℂ)).const_add (y.1 : ℂ)
  have h2 := (hl'.mul_const (B.f y : ℂ)).const_add (y.2 : ℂ)
  have h3 := (curve_deriv (h.der _ (h.mem l hl y)) h1 h2).mul (jac_dl A B l y)
  refine h3.congr_deriv ?_
  simp only [dW, mul_one, zz]
  ring

/-- For fixed `λ` the derivative is a divergence, so it integrates to zero. -/
lemma dW_slice_zero (h : ShiftData A B f f1 f2 Ω bd) {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) :
    ∫ y, dW A B f f1 f2 (l, y) = 0 := by
  obtain ⟨-, -, cP, cQ, cPx, cQy⟩ := bc_all (A := A) (B := B)
  have o := BC.const (S := slab) 1
  have il := (BC.const (S := slab) I).mul bc_l
  have ax := bc_fld A.cx A.bx
  have ay := bc_fld A.cy A.by'
  have bx := bc_fld B.cx B.bx
  have bY := bc_fld B.cy B.by'
  have hP := slice_int h h.c0 h.b0 cP hl
  have hQ := slice_int h h.c0 h.b0 cQ hl
  have hPx := ((slice_int h h.c1 h.b1 ((o.add (il.mul ax)).mul cP) hl).add
    (slice_int h h.c2 h.b2 ((il.mul bx).mul cP) hl)).add (slice_int h h.c0 h.b0 cPx hl)
  have hQy := ((slice_int h h.c1 h.b1 ((il.mul ay).mul cQ) hl).add
    (slice_int h h.c2 h.b2 ((o.add (il.mul bY)).mul cQ) hl)).add (slice_int h h.c0 h.b0 cQy hl)
  have z1 := integral_dx_zero (fun a b => ?_) hP hPx
  · have z2 := integral_dy_zero (fun a b => ?_) hQ hQy
    · rw [← add_zero (0:ℂ), ← z1.trans rfl]
      nth_rewrite 2 [z1.trans z2.symm]
      rw [← integral_add hPx hQy]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [dW, Pi.add_apply, flP, flQ, flPx, flQy, jac, jacL]
      linear_combination (2 * l * A.fy y * B.fx y * f (zz A B l y)) * I_sq
    · have e2 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 b := by
        simpa using ofReal_deriv (hasDerivAt_id b)
      have h1 := (ofReal_deriv (A.hy a b)).const_mul (I * l) |>.const_add (a : ℂ)
      have h2 := e2.add ((ofReal_deriv (B.hy a b)).const_mul (I * l))
      have h3 := (curve_deriv (h.der _ (h.mem l hl (a, b))) h1 h2).mul (flQ_dy A B l a b)
      refine h3.congr_deriv ?_
      simp only [Pi.add_apply, zz]
      ring
  · have e2 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 a := by
      simpa using ofReal_deriv (hasDerivAt_id a)
    have h1 := e2.add ((ofReal_deriv (A.hx a b)).const_mul (I * l))
    have h2 := (ofReal_deriv (B.hx a b)).const_mul (I * l) |>.const_add (b : ℂ)
    have h3 := (curve_deriv (h.der _ (h.mem l hl (a, b))) h1 h2).mul (flP_dx A B l a b)
    refine h3.congr_deriv ?_
    simp only [Pi.add_apply, zz]
    ring

/-- **Shift of the integration plane.** -/
theorem contour_shift (h : ShiftData A B f f1 f2 Ω bd) :
    ∫ y, f (zz A B 1 y) * jac A B 1 y = ∫ y, f (rc y) := by
  have hr : (volume : Measure (ℝ × (ℝ × ℝ))).restrict slab =
      (volume.restrict (Icc 0 1)).prod volume := by
    rw [slab, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hint : Integrable (dW A B f f1 f2) ((volume.restrict (Icc (0:ℝ) 1)).prod volume) := by
    rw [← hr]; exact dW_int h
  have h0 : ∀ y, f (zz A B 0 y) * jac A B 0 y = f (rc y) := fun y => by
    simp [zz, jac, rc]
  have cJ := bc_all (A := A) (B := B) |>.1
  have i1 := slice_int h h.c0 h.b0 cJ (l := 1) ⟨zero_le_one, le_rfl⟩
  have i0 := slice_int h h.c0 h.b0 cJ (l := 0) ⟨le_rfl, zero_le_one⟩
  have ftc : ∀ y, f (zz A B 1 y) * jac A B 1 y - f (zz A B 0 y) * jac A B 0 y =
      ∫ l in Icc (0:ℝ) 1, dW A B f f1 f2 (l, y) := fun y => by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun l => f (zz A B l y) *
      jac A B l y) (fun l hl => dl_deriv h (by rwa [uIcc_of_le zero_le_one] at hl) y) ?_
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (dW_contOn h).comp (by fun_prop : Continuous fun l : ℝ => (l, y)).continuousOn
      fun l hl => ⟨hl, mem_univ _⟩
  have key : ∫ y, (f (zz A B 1 y) * jac A B 1 y - f (zz A B 0 y) * jac A B 0 y) = 0 := by
    simp_rw [ftc]
    rw [integral_integral_swap (f := fun y l => dW A B f f1 f2 (l, y)) hint.swap]
    rw [setIntegral_congr_fun measurableSet_Icc fun l hl => dW_slice_zero h hl]
    simp
  rw [integral_sub i1 i0, sub_eq_zero] at key
  rw [key]
  exact integral_congr_ae (Eventually.of_forall h0)

end shift

end InfoTheory.PaperProofs.PolygonalGaussianSupport
