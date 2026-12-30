import InfoTheory.PaperProofs.Dimension10MubRigiditySupport.Cap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Stack the two ten-row matrices and divide entrywise by their reference
matrices. The resulting 20 by 10 array takes values in the circle. -/
noncomputable section
namespace InfoTheory.PaperProofs.Dimension10MubRigidity
open scoped Real

abbrev Stack := Fin 20 → Fin 10 → Circle
abbrev Chart := Fin 20 → Fin 10 → ℝ

def Normal (z : Stack) : Prop := (∀ i, z i 0 = 1) ∧ (∀ j, z 0 j = 1)
def Rephase (z w : Stack) : Prop :=
  ∃ (r : Fin 20 → Circle) (c : Fin 10 → Circle), ∀ i j, w i j = (r i * c j) * z i j

def canonical (z : Stack) : Stack :=
  fun i j => ((z i 0)⁻¹ * ((z 0 0) * (z 0 j)⁻¹)) * z i j

theorem canonical_normal (z : Stack) : Normal (canonical z) := by
  constructor
  · intro i; simp [canonical]
  · intro j; simp [canonical, ← mul_assoc]

theorem canonical_unique {z w : Stack} (hr : Rephase z w) (hn : Normal w) :
    w = canonical z := by
  obtain ⟨r, c, hr⟩ := hr
  have hi (i : Fin 20) : r i * c 0 = (z i 0)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left ((hr i 0).symm.trans (hn.1 i))
  have hj (j : Fin 10) : r 0 * c j = (z 0 j)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left ((hr 0 j).symm.trans (hn.2 j))
  funext i j
  rw [hr, canonical, ← hi, ← hj, show z 0 0 = (r 0 * c 0)⁻¹ by simp [hi]]
  simp [mul_inv_rev, mul_assoc]

def Principal (x : Chart) : Prop :=
  (∀ i j, x i j ∈ Set.Ioc (-π) π) ∧ (∀ i, x i 0 = 0) ∧ (∀ j, x 0 j = 0)

theorem gauge (z : Stack) : ∃! x : Chart,
    Principal x ∧ Rephase z (fun i j => Circle.exp (x i j)) := by
  let x : Chart := fun i j => Complex.arg (canonical z i j)
  have hn := canonical_normal z
  refine ⟨x, ⟨⟨fun i j => Complex.arg_mem_Ioc _, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i; simp [x, hn.1]
  · intro j; simp [x, hn.2]
  · refine ⟨fun i => (z i 0)⁻¹, fun j => z 0 0 * (z 0 j)⁻¹, fun i j => ?_⟩
    exact Circle.exp_arg _
  · rintro y ⟨⟨h, hi, hj⟩, hr⟩
    have hy : Normal (fun i j => Circle.exp (y i j)) := by
      constructor <;> intro k <;> simp [hi, hj]
    have he := canonical_unique hr hy
    funext i j
    unfold x
    rw [← he]
    exact (Circle.arg_exp (h i j).1 (h i j).2).symm




/-! From certified block operator bounds to injectivity and isolation. -/


variable {X U C : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup C] [NormedSpace ℝ C]

structure LeftEstimate (J : X →L[ℝ] U) (K : X →L[ℝ] C) where
  L : U →L[ℝ] X
  M : C →L[ℝ] X
  defect : ∀ x, ‖L (J x) + M (K x) - x‖ ≤ 0.0004 * ‖x‖
  first : ‖L‖ ≤ 8.05
  second : ‖M‖ ≤ 1.66

variable {J : X →L[ℝ] U} {K : X →L[ℝ] C}

theorem lower (E : LeftEstimate J K) (x : X) :
    0.9996 * ‖x‖ ≤ ‖E.L (J x) + E.M (K x)‖ := by
  have h := E.defect x
  rw [norm_sub_rev] at h
  linarith [(norm_sub_norm_le _ _).trans h]

theorem full_rank (E : LeftEstimate J K) :
    Function.Injective (fun x => (J x, K x)) := by
  intro x y h
  obtain ⟨hj, hk⟩ := Prod.mk.inj h
  have hl := lower E (x - y)
  simp only [map_sub, hj, hk, sub_self, map_zero, add_zero, norm_zero] at hl
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

theorem isolation (E : LeftEstimate J K) (x : X) (hu : ‖J x‖ ≤ 3 * ‖x‖^2)
    (hc : ‖K x‖ ≤ Real.sqrt 10 * (Real.sqrt 10 + 10) * ‖x‖^2)
    (hx : ‖x‖ ≤ 1 / 94) : x = 0 := by
  have hs : Real.sqrt 10 ≤ 3.16228 := by rw [Real.sqrt_le_iff]; norm_num
  have h₁ := (E.L.le_opNorm (J x)).trans (mul_le_mul E.first hu (norm_nonneg _) (by norm_num))
  have h₂ := (E.M.le_opNorm (K x)).trans (mul_le_mul E.second hc (norm_nonneg _) (by norm_num))
  have h₃ : Real.sqrt 10 * (Real.sqrt 10 + 10) ≤ (3.16228 : ℝ) * (3.16228 + 10) :=
    mul_le_mul hs (by linarith) (by positivity) (by norm_num)
  have h₄ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖x‖)
  have h₅ := mul_le_mul_of_nonneg_right hx (norm_nonneg x)
  have h₆ := (lower E x).trans ((norm_add_le _ _).trans (add_le_add h₁ h₂))
  exact norm_le_zero_iff.mp (by linarith only [h₄, h₅, h₆])




/-! Uniform rotation with exact chord cost on the octagon. -/


open scoped Real
open MeasureTheory

def step : ℝ := π/4

theorem step_pos : 0 < step := by unfold step; positivity

def err (x : ℝ) := toIocMod step_pos (-(π/8)) x
def gain (x : ℝ) := Real.cos (err x)

theorem gain_period : Function.Periodic gain step := by
  intro x
  unfold gain err
  rw [toIocMod_add_right]

theorem gain_base : Set.EqOn gain Real.cos (Set.Ioc (-(π/8)) (-(π/8)+step)) := by
  intro x hx
  unfold gain err
  rw [(toIocMod_eq_self step_pos).mpr hx]

theorem gain_int (a b : ℝ) : IntervalIntegrable gain volume a b := by
  apply gain_period.intervalIntegrable (t := -(π/8)) step_pos.ne' _ a b
  have h : -(π/8) ≤ -(π/8)+step := le_add_of_nonneg_right step_pos.le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h,
    integrableOn_congr_fun gain_base measurableSet_Ioc,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le h]
  exact Real.continuous_cos.intervalIntegrable _ _

theorem gain_mean (a : ℝ) : (∫ x in 0..step, gain (x+a)) = 2 * Real.sin (π/8) := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm step,
    gain_period.intervalIntegral_add_eq a (-(π/8))]
  have h : -(π/8) ≤ -(π/8)+step := le_add_of_nonneg_right step_pos.le
  rw [intervalIntegral.integral_congr_ae (g := Real.cos) (by
    filter_upwards with x hx
    rw [Set.uIoc_of_le h] at hx
    exact gain_base hx), integral_cos, show -(π/8)+step = π/8 by unfold step; ring,
    Real.sin_neg]
  ring

theorem gain_constant : step * ((20 - 2.2586^2/10)/2) < 20 * Real.sin (π/8) := by
  have h : Real.sqrt 2 ≤ 1.41421357 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have h' : 0.76536685 ≤ Real.sqrt (2 - Real.sqrt 2) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  rw [Real.sin_pi_div_eight]
  unfold step
  linarith [Real.pi_lt_d6]

theorem rotation (t : Fin 10 → ℝ) :
    ∃ x : ℝ, 10 * (∑ j, (2 - 2 * gain (x + t j))) < 2.2586^2 := by
  let g (j : Fin 10) (x : ℝ) := gain (x + t j)
  have hg (j : Fin 10) (_ : j ∈ Finset.univ) : IntervalIntegrable (g j) volume 0 step :=
    (IntervalIntegrable.comp_add_right_iff (f := gain) (c := t j)).mpr (gain_int _ _)
  have hs : IntervalIntegrable (fun x => ∑ j, g j x) volume 0 step := by
    rw [show (fun x => ∑ j, g j x) = ∑ j, g j by ext x; rw [Finset.sum_apply]]
    exact IntervalIntegrable.sum Finset.univ hg
  let C : ℝ := (20 - 2.2586^2/10)/2
  by_contra! h
  have hh (x : ℝ) (_ : x ∈ Set.Icc 0 step) : (∑ j, g j x) ≤ C := by
    have hx := h x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hx
    unfold C g
    norm_num at hx
    linarith
  have hi := intervalIntegral.integral_mono_on step_pos.le hs
    (intervalIntegrable_const (c := C)) hh
  rw [intervalIntegral.integral_finsetSum hg, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hi
  simp only [g, gain_mean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    C] at hi
  norm_num only [Nat.cast_ofNat] at hi
  linarith [gain_constant]





open scoped Real

abbrev Digit := Fin 8
abbrev Word := Fin 10 → Digit

def angle (k : Digit) : ℝ := (k.val : ℝ) * step

def digit (k : ℤ) : Digit := ⟨(k % 8).toNat, by omega⟩

theorem digit_eq (k : ℤ) : cis (angle (digit k)) = cis (k • step) := by
  have he : k • step = angle (digit k) + (k / 8 : ℤ) * (2 * π) := by
    have h : (k : ℝ) = ((digit k).val : ℝ) + 8 * ((k / 8 : ℤ) : ℝ) := by
      exact_mod_cast (show k = ((digit k).val : ℤ) + 8 * (k / 8) by unfold digit; simp; omega)
    rw [zsmul_eq_mul]
    unfold angle step
    linear_combination (π/4)*h
  rw [he, cis_add]
  have hc : cis (((k / 8 : ℤ) : ℝ) * (2 * π)) = 1 := by
    unfold cis
    push_cast
    rw [mul_assoc, Complex.exp_int_mul_two_pi_mul_I]
  rw [hc, mul_one]

def root (q : Word) := torus (fun j => angle (q j))
def nearby (q : Word) (u : Angles) := torus (fun j => angle (q j) + u j)

theorem shift_R (A : Op) (t : Angles) (x : ℝ) :
    R A (torus fun j => x + t j) = R A (torus t) := by
  have eq : (torus fun j => x + t j) = cis x • torus t := by
    ext j : 1
    exact cis_add _ _
  unfold R residual
  rw [eq, map_smul]
  congr 1
  ext j : 1
  change ‖cis x * (A (torus t)) j‖ - _ = ‖(A (torus t)) j‖ - _
  rw [norm_mul, cis_unit, one_mul]

theorem chord (a t : ℝ) : ‖cis a - cis (a + t)‖^2 = 2 - 2 * Real.cos t := by
  rw [cis_add, ← mul_one_sub, norm_mul, cis_unit, one_mul, norm_sub_rev,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, cis_unit]
  simp [cis, Complex.exp_ofReal_mul_I_re]
  ring

theorem coarse_bound (A : Op) (ha : Scaled A) (q : Word) (u : Angles)
    (h : 10 * (∑ j, (2 - 2 * Real.cos (u j))) < 2.2586^2) :
    R A (root q) ≤ R A (nearby q u) + 2.2586 := by
  have he := residual_le (Real.sqrt 10) (A (root q)) (A (nearby q u))
  rw [← map_sub, ha] at he
  refine he.trans (add_le_add_right ?_ _)
  rw [← sq_le_sq₀ (by positivity) (by norm_num), mul_pow, Real.sq_sqrt (by norm_num),
    EuclideanSpace.norm_sq_eq]
  refine le_trans (le_of_eq ?_) h.le
  congr 1
  exact Finset.sum_congr rfl fun j _ => chord (angle (q j)) (u j)

def Feasible (A B : Op) (t : Angles) (s : ℝ) (q : Word) : Prop :=
  q 9 = 0 ∧ max (R A (root q)) (R B (root q)) ≤ s + 2.2586 ∧
  ∃ u : Angles, (∀ j, |u j| ≤ π/8) ∧
    R A (nearby q u) = R A (torus t) ∧ R B (nearby q u) = R B (torus t)

theorem feasible_exists (A B : Op) (ha : Scaled A) (hb : Scaled B) (t : Angles)
    (s : ℝ) (h : max (R A (torus t)) (R B (torus t)) ≤ s) :
    ∃ q, Feasible A B t s q := by
  obtain ⟨x, hx⟩ := rotation t
  let k (j : Fin 10) := toIocDiv step_pos (-(π/8)) (x + t j)
  let q : Word := fun j => digit (k j - k 9)
  let u : Angles := fun j => err (x + t j)
  have hu (j : Fin 10) : |u j| ≤ π/8 := by
    obtain ⟨h₁, h₂⟩ := toIocMod_mem_Ioc step_pos (-(π/8)) (x + t j)
    change _ ≤ -(π/8) + π/4 at h₂
    rw [abs_le]
    exact ⟨h₁.le, h₂.trans (by linarith)⟩
  have eq : nearby q u = torus (fun j => x - k 9 • step + t j) := by
    ext j : 1
    change cis (angle (digit (k j - k 9)) + u j) = cis (x - k 9 • step + t j)
    rw [cis_add, digit_eq, ← cis_add, sub_smul]
    have hk : u j + k j • step = x + t j := toIocMod_add_toIocDiv_zsmul step_pos _ _
    congr 1
    linarith
  have he (T : Op) : R T (nearby q u) = R T (torus t) := by rw [eq, shift_R]
  refine ⟨q, by simp [q, digit], ?_, u, hu, he A, he B⟩
  rw [max_le_iff] at h ⊢
  have hc (T : Op) (ht : Scaled T) := (coarse_bound T ht q u hx).trans
    (le_of_eq (congrArg (· + (2.2586 : ℝ)) (he T)))
  exact ⟨(hc A ha).trans (by linarith [h.1]), (hc B hb).trans (by linarith [h.2])⟩

def idx (q : Word) : ℕ := ∑ j, (q j).val * 8^j.val

/-- A normalized monomial symmetry permutes coordinates and multiplies by unit
phases. The common phase that normalizes the final digit is absorbed into v. -/
def Image (A B : Op) (q p : Word) : Prop :=
  p 9 = 0 ∧ ∃ (σ : Equiv.Perm (Fin 10)) (v : Fin 10 → ℂ) (T : Vec → Vec),
    (∀ z j, (T z) j = v j * z (σ j)) ∧ T (root q) = root p ∧
    (∀ z, R A (T z) = R A z) ∧ (∀ z, R B (T z) = R B z)

theorem image_feasible {A B : Op} {t : Angles} {s : ℝ} {q p : Word}
    (hq : Feasible A B t s q) (hp : Image A B q p) : Feasible A B t s p := by
  obtain ⟨_, hm, u, hu, ha, hb⟩ := hq
  obtain ⟨h₀, σ, v, T, hT, he, hA, hB⟩ := hp
  have he' : nearby p (u ∘ σ) = T (nearby q u) := by
    ext j : 1
    rw [hT]
    have hj := congrArg (fun z : Vec => z j) he
    change (T (root q)) j = (root p) j at hj
    rw [hT] at hj
    change v j * cis (angle (q (σ j))) = cis (angle (p j)) at hj
    change cis (angle (p j) + u (σ j)) = v j * cis (angle (q (σ j)) + u (σ j))
    rw [cis_add, cis_add, ← hj, mul_assoc]
  exact ⟨h₀, by rw [← he, hA, hB]; exact hm, u ∘ σ, fun j => hu (σ j),
    by rw [he', hA, ha], by rw [he', hB, hb]⟩

theorem coarse (A B : Op) (ha : Scaled A) (hb : Scaled B) (t : Angles)
    (s : ℝ) (h : max (R A (torus t)) (R B (torus t)) ≤ s) :
    ∃ q, Feasible A B t s q ∧ ∀ p, Image A B q p → idx q ≤ idx p := by
  classical
  let F := Finset.univ.filter (Feasible A B t s)
  have hf (p : Word) : p ∈ F ↔ Feasible A B t s p := by simp [F]
  obtain ⟨w, hw⟩ := feasible_exists A B ha hb t s h
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image F idx ⟨w, (hf w).mpr hw⟩
  have H := (hf q).mp hq
  exact ⟨q, H, fun p hp => hmin p ((hf p).mpr (image_feasible H hp))⟩






open MeasureTheory
open scoped ComplexConjugate

theorem first_chord (x : ℝ) : ‖cis x - 1‖ ≤ |x| := by
  unfold cis
  rw [mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem second_chord (x : ℝ) : ‖cis x - 1 - x * Complex.I‖ ≤ x^2/2 := by
  by_cases hx : x = 0
  · simp [hx, cis]
  let c : ℂ := x * Complex.I
  have hc : c ≠ 0 := by simp [c, hx]
  let f (s : ℝ) := Complex.exp (c * s)
  have hf : Continuous f := by unfold f; fun_prop
  have he : (∫ s in (0:ℝ)..1, f s - 1) = (cis x - 1) / c - 1 := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const]
    unfold f
    rw [integral_exp_mul_complex hc, intervalIntegral.integral_const]
    simp [c, cis]
  have hi : ‖∫ s in (0:ℝ)..1, f s - 1‖ ≤ ∫ s in (0:ℝ)..1, |x| * s := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
      ((continuous_const.mul continuous_id').intervalIntegrable _ _)
    filter_upwards with s hs
    have eq : f s = cis (x * s) := by unfold f cis c; rw [Complex.ofReal_mul]; ring_nf
    rw [eq]
    simpa [abs_mul, abs_of_nonneg hs.1.le] using first_chord (x * s)
  rw [he, intervalIntegral.integral_const_mul, integral_id] at hi
  have h := mul_le_mul_of_nonneg_right hi (norm_nonneg c)
  rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hc, one_mul] at h
  have hn : ‖c‖ = |x| := by simp [c]
  rw [hn] at h
  change ‖cis x - 1 - c‖ ≤ _
  exact h.trans (by nlinarith [sq_abs x])

abbrev Row := Fin 10 → ℝ
abbrev Weights := Fin 10 → ℂ

def energy (a : Row) := ∑ j, a j ^ 2
def changeSum (w : Weights) (a b : Row) :=
  ∑ j, w j * (cis (a j - b j) - 1)
def linearSum (w : Weights) (a b : Row) :=
  ∑ j, w j * ((a j - b j : ℝ) : ℂ)

theorem pair_error (w : Weights) (hw : ∀ j, ‖w j‖ = 1) (a b : Row) :
    ‖changeSum w a b - linearSum w a b * Complex.I‖ ≤ energy a + energy b := by
  unfold changeSum linearSum energy
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_assoc, ← mul_sub, norm_mul, hw, one_mul]
  exact (second_chord _).trans (by nlinarith [sq_nonneg (a j + b j)])

theorem pair_change (w : Weights) (hw : ∀ j, ‖w j‖ = 1) (a b : Row) :
    ‖changeSum w a b‖ ^ 2 ≤ 20 * (energy a + energy b) := by
  have hl : ‖changeSum w a b‖ ≤ ∑ j, |a j - b j| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, hw, one_mul]
    exact first_chord _
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 10 => (1:ℝ))
    (fun j => |a j - b j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one, sq_abs] at hc
  refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans (hc.trans ?_)
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (a j + b j)]

def cross (z : ℂ) (w : Weights) (a b : Row) :=
  (10 - ‖z + changeSum w a b‖^2)/2
def crossLinear (z : ℂ) (w : Weights) (a b : Row) :=
  (conj z * linearSum w a b).im

theorem cross_error (z : ℂ) (hz : ‖z‖ = Real.sqrt 10) (w : Weights)
    (hw : ∀ j, ‖w j‖ = 1) (a b : Row) :
    |cross z w a b - crossLinear z w a b| ≤
      (Real.sqrt 10 + 10) * (energy a + energy b) := by
  let d := changeSum w a b
  let e := d - linearSum w a b * Complex.I
  have he : cross z w a b - crossLinear z w a b =
      -(conj z * e).re - ‖d‖^2/2 := by
    unfold cross crossLinear
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
      hz, Real.sq_sqrt (by norm_num), Complex.normSq_eq_norm_sq]
    simp only [e, d, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ ‖d‖^2/2)]
  have h := Complex.abs_re_le_norm (conj z * e)
  rw [norm_mul, Complex.norm_conj, hz] at h
  have he' : ‖e‖ ≤ energy a + energy b := pair_error w hw a b
  have h' := h.trans (mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg _))
  have h'' : ‖d‖ ^ 2 ≤ 20 * (energy a + energy b) := pair_change w hw a b
  linarith





open Finset

abbrev Idx := Fin 10
abbrev Phases := Idx → Row
def total (a : Phases) := ∑ i, energy (a i)

theorem energy_nn (u : Row) : 0 ≤ energy u := sum_nonneg fun _ _ => sq_nonneg _
theorem energy_le_total (a : Phases) (i : Idx) : energy (a i) ≤ total a :=
  single_le_sum (f := fun j => energy (a j)) (fun _ _ => energy_nn _) (mem_univ i)

theorem offdiag_sum (r : Idx → ℝ) :
    (∑ i, ∑ j, if i < j then r i + r j else 0) = 9 * ∑ i, r i := by
  let f := fun i j => if i < j then r i + r j else 0
  have h (i j : Idx) : f i j + f j i = (r i + r j) - (if j = i then 2*r i else 0) := by
    unfold f
    rcases lt_trichotomy i j with h|h|h
    · simp [h, h.not_gt, h.ne']
    · subst j; simp; ring
    · simp [h, h.not_gt, h.ne, add_comm]
  change (∑ i, ∑ j, f i j) = _
  have he : (∑ i, ∑ j, f i j) + (∑ j, ∑ i, f i j) =
      18 * ∑ i, r i := by
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib, h, sum_sub_distrib, sum_add_distrib, sum_const,
      sum_ite_eq', mem_univ, ite_true, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, ← mul_sum]
    ring
  rw [sum_comm (f := fun j i => f i j)] at he
  linarith

theorem unit_total (a : Phases) (f : Idx → Idx → ℂ)
    (hf : ∀ i j, i < j → ‖f i j‖ ≤ energy (a i) + energy (a j)) :
    (∑ i, ∑ j, if i < j then ‖f i j‖^2 else 0) ≤ 9 * total a ^ 2 := by
  have he := offdiag_sum fun i => energy (a i)
  have hh : 9 * total a ^ 2 =
      (∑ i, ∑ j, if i < j then energy (a i) + energy (a j) else 0) * total a := by
    rw [he]; unfold total; ring
  rw [hh, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  split
  · next hij =>
      have h : energy (a i) + energy (a j) ≤ total a := by
        rw [← sum_pair hij.ne (f := fun k => energy (a k))]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => energy_nn _)
      rw [sq]
      exact mul_le_mul (hf i j hij) ((hf i j hij).trans h) (norm_nonneg _)
        (add_nonneg (energy_nn _) (energy_nn _))
  · simp

theorem cross_total (a b : Phases) (g : Idx → Idx → ℝ)
    (hg : ∀ i j, |g i j| ≤ (Real.sqrt 10 + 10) * (energy (a i) + energy (b j))) :
    (∑ i, ∑ j, g i j ^ 2) ≤
      (Real.sqrt 10 * (Real.sqrt 10 + 10) * (total a + total b))^2 := by
  let C := Real.sqrt 10 + 10
  have h (i j : Idx) : g i j ^ 2 ≤
      C^2 * (total a + total b) * (energy (a i) + energy (b j)) := by
    rw [← sq_abs, sq]
    refine (mul_le_mul (hg i j) (hg i j) (abs_nonneg _)
      ((abs_nonneg _).trans (hg i j))).trans ?_
    have hi := add_le_add (energy_le_total a i) (energy_le_total b j)
    have h' := mul_le_mul_of_nonneg_right hi
      (mul_nonneg (sq_nonneg C) (add_nonneg (energy_nn (a i)) (energy_nn (b j))))
    unfold C at *
    linarith
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans ?_
  simp_rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  unfold C total
  exact le_of_eq (by ring)

run_cmd do
  for result in #[``canonical_normal, ``canonical_unique, ``gauge, ``lower, ``full_rank, ``isolation, ``step_pos, ``gain_period, ``gain_base, ``gain_int, ``gain_mean, ``gain_constant, ``rotation, ``digit_eq, ``shift_R, ``chord, ``coarse_bound, ``feasible_exists, ``image_feasible, ``coarse, ``first_chord, ``second_chord, ``pair_error, ``pair_change, ``cross_error, ``energy_nn, ``energy_le_total, ``offdiag_sum, ``unit_total, ``cross_total] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dimension10MubRigidity
