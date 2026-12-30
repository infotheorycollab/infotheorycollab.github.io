import InfoTheory.PaperProofs.SibsonLargeOrderSupport.FlatKernel
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Uniform Spherical Laplace Asymptotic (Lemma 3, Step A)

This file establishes Step A of Lemma 3 (`lem:sphere`) in `paper/sibson-large-order/main.tex`:
1. Orthogonal invariance of the spherical surface measure `volume.toSphere` on `S^{n-1} ⊂ ℝ^n`.
2. Construction of an orthogonal reflection `O_v ∈ O(n)` mapping `e_{n-1}` to any unit vector `v`.
3. Exact spherical cap change-of-variables formula on the upper cap `{u ∈ S^{n-1} : u_{n-1} ≥ 1/2}`
   derived directly from `Measure.toSphere` and `integral_image_eq_integral_abs_det_fderiv_smul`.
4. The uniform spherical Laplace asymptotic \eqref{eq:angular}:
   for every `ψ` continuous on `∂B_A`, the normalized error `η_ψ(ℓ, v)` has a nonincreasing tail
   supremum `ε_ψ(ℓ₀) = sup_{ℓ ≥ ℓ₀, v ∈ S^{n-1}} |η_ψ(ℓ, v)|` vanishing as `ℓ₀ → ∞`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Pointwise

namespace InfoTheory.PaperProofs.SibsonLargeOrder

/-! ### 1. Orthogonal Invariance of `volume.toSphere` and Householder Reflection -/

/-- The restriction of a linear isometry equivalence `O : E n ≃ₗᵢ[ℝ] E n` to the unit sphere
as a homeomorphism. -/
noncomputable def sphereHomeomorphOfLinearIsometryEquiv {n : ℕ} (O : E n ≃ₗᵢ[ℝ] E n) :
    Metric.sphere (0 : E n) 1 ≃ₜ Metric.sphere (0 : E n) 1 where
  toFun u := ⟨O u.1, by simp [Metric.mem_sphere, dist_zero_right, O.norm_map,
    show ‖u.1‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using u.2]⟩
  invFun u := ⟨O.symm u.1, by simp [Metric.mem_sphere, dist_zero_right, O.symm.norm_map,
    show ‖u.1‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using u.2]⟩
  left_inv u := Subtype.ext (O.symm_apply_apply u.1)
  right_inv u := Subtype.ext (O.apply_symm_apply u.1)
  continuous_toFun := (O.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (O.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Set-level polar cone identity: `Ioo 0 1 • s` equals the image of the product `s × (0, 1)`
under `homeomorphUnitSphereProd`. -/
lemma Ioo_smul_sphere_eq_preimage {n : ℕ} (s : Set (Metric.sphere (0 : E n) 1)) :
    Ioo (0 : ℝ) 1 • ((↑) '' s) =
      (Subtype.val : ({0}ᶜ : Set (E n)) → E n) ''
        (homeomorphUnitSphereProd (E n) ⁻¹' (s ×ˢ Iio ⟨1, mem_Ioi.mpr zero_lt_one⟩)) := by
  ext x
  constructor
  · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    have hne : r • u.1 ≠ 0 := smul_ne_zero hr0.ne' (by
      intro h0
      have h1 : ‖u.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
      rw [h0, norm_zero] at h1; norm_num at h1)
    refine ⟨⟨r • u.1, hne⟩, ⟨?_, ?_⟩, rfl⟩
    · have hnorm : ‖r • u.1‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le,
            show ‖u.1‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using u.2, mul_one]
      have hfst : (homeomorphUnitSphereProd (E n) ⟨r • u.1, hne⟩).1 = u := by
        apply Subtype.ext
        simp [homeomorphUnitSphereProd, homeomorphSphereProd, hnorm, inv_smul_smul₀ hr0.ne']
      rwa [hfst]
    · simp only [mem_Iio, homeomorphUnitSphereProd, homeomorphSphereProd, Homeomorph.coe_trans,
        Function.comp_apply, Subtype.mk_lt_mk]
      have hnorm : ‖r • u.1‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le,
            show ‖u.1‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using u.2, mul_one]
      simpa [hnorm] using hr1
  · rintro ⟨⟨x, hne⟩, ⟨hu, hr1⟩, rfl⟩
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hne
    have hnorm_lt : ‖x‖ < 1 := by
      simpa [mem_Iio, homeomorphUnitSphereProd, homeomorphSphereProd] using hr1
    refine ⟨‖x‖, ⟨hxpos, hnorm_lt⟩, ‖x‖⁻¹ • x,
      ⟨(homeomorphUnitSphereProd (E n) ⟨x, hne⟩).1, hu,
        by simp [homeomorphUnitSphereProd, homeomorphSphereProd]⟩, ?_⟩
    exact smul_inv_smul₀ hxpos.ne' x

/-- Orthogonal invariance of `volume.toSphere`: every linear isometry equivalence preserves
the spherical surface measure `volume.toSphere`. -/
lemma measurePreserving_toSphere_of_linearIsometryEquiv {n : ℕ} (O : E n ≃ₗᵢ[ℝ] E n) :
    MeasurePreserving (sphereHomeomorphOfLinearIsometryEquiv O)
      (volume : Measure (E n)).toSphere (volume : Measure (E n)).toSphere := by
  set f := sphereHomeomorphOfLinearIsometryEquiv O
  refine ⟨f.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply f.measurable hs,
      Measure.toSphere_apply' volume (f.measurable hs),
      Measure.toSphere_apply' volume hs]
  congr 1
  have hpre : Ioo (0 : ℝ) 1 • ((↑) '' (f ⁻¹' s)) = O ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨r, hr, O u.1, ⟨f u, hu, rfl⟩, by simp [map_smul]⟩
    · rintro ⟨r, hr, _, ⟨v, hv, rfl⟩, hOx⟩
      refine ⟨r, hr, O.symm v.1, ⟨f.symm v, by simpa using hv, rfl⟩, ?_⟩
      have hx : x = O.symm (r • v.1) := by rw [show r • v.1 = O x from hOx, O.symm_apply_apply]
      rw [hx, map_smul]
  rw [hpre]
  have hO : Measure.map O (volume : Measure (E n)) = volume := O.measurePreserving.map_eq
  have hmeas_cone : MeasurableSet (Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : E n) 1 → E n) '' s)) := by
    rw [Ioo_smul_sphere_eq_preimage s]
    exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image.mpr
      ((hs.prod measurableSet_Iio).preimage (homeomorphUnitSphereProd (E n)).continuous.measurable)
  rw [← Measure.map_apply O.continuous.measurable hmeas_cone, hO]

lemma integral_toSphere_comp_linearIsometryEquiv {n : ℕ} (O : E n ≃ₗᵢ[ℝ] E n)
    (g : E n → ℝ) :
    ∫ u : Metric.sphere (0 : E n) 1, g (O u.1) ∂(volume : Measure (E n)).toSphere =
      ∫ u : Metric.sphere (0 : E n) 1, g u.1 ∂(volume : Measure (E n)).toSphere :=
  (measurePreserving_toSphere_of_linearIsometryEquiv O).integral_comp
    (sphereHomeomorphOfLinearIsometryEquiv O).measurableEmbedding
    (fun u : Metric.sphere (0 : E n) 1 => g u.1)

/-- The last standard basis vector `e_{n-1} ∈ E n` (for `1 ≤ n`). -/
noncomputable def eLast {n : ℕ} (hn : 1 ≤ n) : E n :=
  EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)

lemma norm_eLast {n : ℕ} (hn : 1 ≤ n) : ‖eLast hn‖ = 1 := by
  unfold eLast
  simpa using (EuclideanSpace.norm_single (i := (⟨n - 1, by omega⟩ : Fin n)) (1 : ℝ))

/-- Householder reflection in `E n` mapping `e_{n-1}` to any unit vector `v`. -/
lemma exists_linearIsometryEquiv_eLast_eq {n : ℕ} (hn : 1 ≤ n)
    {v : E n} (hv : ‖v‖ = 1) :
    ∃ O : E n ≃ₗᵢ[ℝ] E n, O (eLast hn) = v := by
  by_cases hve : v = eLast hn
  · exact ⟨LinearIsometryEquiv.refl ℝ (E n), by simp [hve]⟩
  · let w : E n := v - eLast hn
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hve
    have hw_norm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let L : E n →ₗ[ℝ] E n :=
      { toFun := fun x => x - (2 * inner ℝ x w / ‖w‖ ^ 2) • w
        map_add' := fun x y => by
          change (x + y) - (2 * inner ℝ (x + y) w / ‖w‖ ^ 2) • w =
            (x - (2 * inner ℝ x w / ‖w‖ ^ 2) • w) + (y - (2 * inner ℝ y w / ‖w‖ ^ 2) • w)
          rw [inner_add_left, mul_add, add_div, add_smul]; abel
        map_smul' := fun c x => by
          change c • x - (2 * inner ℝ (c • x) w / ‖w‖ ^ 2) • w =
            c • (x - (2 * inner ℝ x w / ‖w‖ ^ 2) • w)
          rw [inner_smul_left, RCLike.conj_to_real]
          have hsmul : (2 * (c * inner ℝ x w) / ‖w‖ ^ 2) • w =
              c • ((2 * inner ℝ x w / ‖w‖ ^ 2) • w) := by
            rw [smul_smul]; congr 1; ring
          rw [hsmul, ← smul_sub] }
    have hL_norm : ∀ x : E n, ‖L x‖ = ‖x‖ := by
      intro x
      set α : ℝ := 2 * inner ℝ x w / ‖w‖ ^ 2
      have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
        change ‖x - α • w‖ ^ 2 = ‖x‖ ^ 2
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have h1 : α * ‖w‖ ^ 2 = 2 * inner ℝ x w := div_mul_cancel₀ _ hw_norm_pos.ne'
        have h2 : α ^ 2 * ‖w‖ ^ 2 = 2 * (α * inner ℝ x w) := by
          rw [sq, mul_assoc, h1]; ring
        linarith
      nlinarith [norm_nonneg (L x), norm_nonneg x]
    have hL_invol : ∀ x : E n, L (L x) = x := by
      intro x
      have hinner : inner ℝ (L x) w = -inner ℝ x w := by
        show inner ℝ (x - (2 * inner ℝ x w / ‖w‖ ^ 2) • w) w = -inner ℝ x w
        rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        field_simp [hw_norm_pos.ne']
        ring
      show (L x) - (2 * inner ℝ (L x) w / ‖w‖ ^ 2) • w = x
      rw [hinner]
      show (x - (2 * inner ℝ x w / ‖w‖ ^ 2) • w) - (2 * -inner ℝ x w / ‖w‖ ^ 2) • w = x
      rw [mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
    let O : E n ≃ₗᵢ[ℝ] E n :=
      { toLinearEquiv := LinearEquiv.ofInvolutive L hL_invol
        norm_map' := hL_norm }
    refine ⟨O, ?_⟩
    show eLast hn - (2 * inner ℝ (eLast hn) w / ‖w‖ ^ 2) • w = v
    have hinner_e : 2 * inner ℝ (eLast hn) w = -(‖w‖ ^ 2) := by
      have hw_sq : ‖w‖ ^ 2 = 2 - 2 * inner ℝ (eLast hn) v := by
        show ‖v - eLast hn‖ ^ 2 = 2 - 2 * inner ℝ (eLast hn) v
        rw [norm_sub_sq_real, hv, norm_eLast hn, real_inner_comm]
        ring
      have h1 : inner ℝ (eLast hn) w = inner ℝ (eLast hn) v - 1 := by
        show inner ℝ (eLast hn) (v - eLast hn) = inner ℝ (eLast hn) v - 1
        rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_eLast hn, one_pow]
      linarith
    rw [hinner_e, neg_div, div_self hw_norm_pos.ne', neg_one_smul, sub_neg_eq_add]
    simp [w]

/-! ### 2. Spherical Cap Coordinate Chart and Jacobian Formula -/

/-- The upper spherical cap `C = {u ∈ S^{n-1} : u_{n-1} ≥ 1/2}`. -/
def upperCap {n : ℕ} (hn : 1 ≤ n) : Set (Metric.sphere (0 : E n) 1) :=
  { u | (1 / 2 : ℝ) ≤ u.1 ⟨n - 1, by omega⟩ }

lemma measurableSet_upperCap {n : ℕ} (hn : 1 ≤ n) : MeasurableSet (upperCap hn) := by
  have hcont : Continuous (fun u : Metric.sphere (0 : E n) 1 => u.1 ⟨n - 1, by omega⟩) :=
    (EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).continuous.comp continuous_subtype_val
  exact (isClosed_le continuous_const hcont).measurableSet

/-- Lifting `w ∈ E (n - 1)` to the upper hemisphere `(w, √(1 - ‖w‖^2)) ∈ E n`. -/
noncomputable def liftCap {n : ℕ} (hn : 1 ≤ n) (w : E (n - 1)) : E n :=
  WithLp.toLp 2 fun i : Fin n =>
    if h : i.1 < n - 1 then w ⟨i.1, h⟩
    else Real.sqrt (1 - ‖w‖ ^ 2)

lemma liftCap_norm_sq {n : ℕ} (hn : 1 ≤ n) {w : E (n - 1)} (hw : ‖w‖ ^ 2 ≤ 1) :
    ‖liftCap hn w‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : (∑ i : Fin n, ‖liftCap hn w i‖ ^ 2) =
      (∑ j : Fin (n - 1), ‖w j‖ ^ 2) + (Real.sqrt (1 - ‖w‖ ^ 2)) ^ 2 := by
    have hfin : (Finset.univ : Finset (Fin n)) =
        insert ⟨n - 1, by omega⟩ (Finset.univ.image fun j : Fin (n - 1) => ⟨j.1, by omega⟩) := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, Fin.mk.injEq, true_iff]
      by_cases h : i = n - 1
      · left; exact h
      · right; exact ⟨⟨i, by omega⟩, trivial, rfl⟩
    rw [hfin, Finset.sum_insert]
    · rw [Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by simpa using h))]
      have h1 : ∀ j : Fin (n - 1), ‖liftCap hn w ⟨j.1, by omega⟩‖ ^ 2 = ‖w j‖ ^ 2 := by
        intro j; simp [liftCap, j.2]
      have h2 : ‖liftCap hn w ⟨n - 1, by omega⟩‖ ^ 2 = (Real.sqrt (1 - ‖w‖ ^ 2)) ^ 2 := by
        simp [liftCap, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [h2, Finset.sum_congr rfl fun j _ => h1 j, add_comm]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j h; have := congr_arg Fin.val h; dsimp at this; omega
  rw [hsum, ← EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by linarith)]
  ring

lemma liftCap_norm {n : ℕ} (hn : 1 ≤ n) {w : E (n - 1)} (hw : ‖w‖ ^ 2 ≤ 1) :
    ‖liftCap hn w‖ = 1 := by
  have h := liftCap_norm_sq hn hw
  nlinarith [norm_nonneg (liftCap hn w)]

lemma liftCap_last {n : ℕ} (hn : 1 ≤ n) (w : E (n - 1)) :
    liftCap hn w ⟨n - 1, by omega⟩ = Real.sqrt (1 - ‖w‖ ^ 2) := by
  simp [liftCap]

lemma liftCap_init {n : ℕ} (hn : 1 ≤ n) (w : E (n - 1)) (j : Fin (n - 1)) :
    liftCap hn w ⟨j.1, by omega⟩ = w j := by
  simp [liftCap, j.2]

lemma continuous_liftCap {n : ℕ} (hn : 1 ≤ n) : Continuous (liftCap hn) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  split_ifs with h
  · exact (EuclideanSpace.proj (⟨i.1, h⟩ : Fin (n - 1))).continuous
  · fun_prop

/-- Isometric coordinate split `E n ≃ₗᵢ[ℝ] E (n - 1) × ℝ` separating the last coordinate. -/
noncomputable def splitLastEquiv {n : ℕ} (hn : 1 ≤ n) :
    E n ≃ₗᵢ[ℝ] WithLp 2 (E (n - 1) × ℝ) where
  toFun y := WithLp.toLp 2 (WithLp.toLp 2 (fun j : Fin (n - 1) => y ⟨j.1, by omega⟩),
    y ⟨n - 1, by omega⟩)
  invFun p := WithLp.toLp 2 fun i : Fin n =>
    if h : i.1 < n - 1 then (WithLp.ofLp p).1 ⟨i.1, h⟩ else (WithLp.ofLp p).2
  map_add' x y := by apply WithLp.ofLp_injective; ext <;> simp
  map_smul' c x := by apply WithLp.ofLp_injective; ext <;> simp
  left_inv y := by
    ext ⟨i, hi⟩
    by_cases h : i < n - 1
    · simp [h]
    · have hi' : i = n - 1 := by omega
      subst hi'; simp
  right_inv p := by
    apply WithLp.ofLp_injective
    ext
    · simp
    · simp
  norm_map' y := by
    change ‖WithLp.toLp 2 ((WithLp.toLp 2 (fun j : Fin (n - 1) => y ⟨j.1, by omega⟩) : E (n - 1)),
      y ⟨n - 1, by omega⟩)‖ = ‖y‖
    have hsq : ‖WithLp.toLp 2 ((WithLp.toLp 2 (fun j : Fin (n - 1) => y ⟨j.1, by omega⟩) : E (n - 1)),
        y ⟨n - 1, by omega⟩)‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hfin : (Finset.univ : Finset (Fin n)) =
          insert ⟨n - 1, by omega⟩ (Finset.univ.image fun j : Fin (n - 1) => ⟨j.1, by omega⟩) := by
        ext ⟨i, hi⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, Fin.mk.injEq, true_iff]
        by_cases h : i = n - 1
        · left; exact h
        · right; exact ⟨⟨i, by omega⟩, trivial, rfl⟩
      conv_rhs => rw [hfin]
      rw [Finset.sum_insert, Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by simpa using h)),
          add_comm]
      · rfl
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j h; have := congr_arg Fin.val h; dsimp at this; omega
    nlinarith [norm_nonneg y, norm_nonneg (WithLp.toLp 2
      ((WithLp.toLp 2 (fun j : Fin (n - 1) => y ⟨j.1, by omega⟩) : E (n - 1)), y ⟨n - 1, by omega⟩))]

lemma measurePreserving_splitLast {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (fun y : E n =>
      ((WithLp.toLp 2 (fun j : Fin (n - 1) => y ⟨j.1, by omega⟩) : E (n - 1)),
       y ⟨n - 1, by omega⟩))
      (volume : Measure (E n)) ((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)) := by
  have h1 := (splitLastEquiv hn).measurePreserving
  have h3 : MeasurePreserving (WithLp.ofLp : WithLp 2 (E (n - 1) × ℝ) → E (n - 1) × ℝ)
      volume ((volume : Measure (E (n - 1))).prod (volume : Measure ℝ)) :=
    WithLp.volume_preserving_ofLp (E (n - 1)) ℝ
  exact h3.comp h1

/-- The cone parametrization `Ψ : E n → E n` sending `(w, r)` to `(r • w, r * √(1 - ‖w‖^2))`. -/
noncomputable def coneMap {n : ℕ} (hn : 1 ≤ n) (y : E n) : E n :=
  let r := y ⟨n - 1, by omega⟩
  let wSq := ∑ j : Fin (n - 1), (y ⟨j.1, by omega⟩) ^ 2
  WithLp.toLp 2 fun i : Fin n =>
    if i.1 < n - 1 then r * y i
    else r * Real.sqrt (1 - wSq)

/-- The domain `S = {y ∈ E n : ∑_{j < n-1} y_j^2 ≤ 3/4, 0 < y_{n-1} < 1}` of `coneMap`. -/
def coneDomain {n : ℕ} (hn : 1 ≤ n) : Set (E n) :=
  { y | (∑ j : Fin (n - 1), (y ⟨j.1, by omega⟩) ^ 2) ≤ 3 / 4 ∧
        0 < y ⟨n - 1, by omega⟩ ∧ y ⟨n - 1, by omega⟩ < 1 }

lemma measurableSet_coneDomain {n : ℕ} (hn : 1 ≤ n) : MeasurableSet (coneDomain hn) := by
  have h1 : MeasurableSet { y : E n | (∑ j : Fin (n - 1), (y ⟨j.1, by omega⟩) ^ 2) ≤ 3 / 4 } := by
    have hcont : Continuous (fun y : E n => ∑ j : Fin (n - 1), (y ⟨j.1, by omega⟩) ^ 2) := by
      fun_prop
    exact (isClosed_le hcont continuous_const).measurableSet
  have h2 : MeasurableSet { y : E n | 0 < y ⟨n - 1, by omega⟩ } :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).continuous).measurableSet
  have h3 : MeasurableSet { y : E n | y ⟨n - 1, by omega⟩ < 1 } :=
    (isOpen_lt (EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).continuous continuous_const).measurableSet
  exact h1.inter (h2.inter h3)

lemma coneMap_image_coneDomain {n : ℕ} (hn : 1 ≤ n) :
    coneMap hn '' coneDomain hn = Ioo (0 : ℝ) 1 • ((↑) '' upperCap hn) := by
  ext x
  constructor
  · rintro ⟨y, ⟨hw, hr0, hr1⟩, rfl⟩
    set r := y ⟨n - 1, by omega⟩
    set w : E (n - 1) := WithLp.toLp 2 fun j : Fin (n - 1) => y ⟨j.1, by omega⟩
    have hw_sq : ‖w‖ ^ 2 = ∑ j : Fin (n - 1), (y ⟨j.1, by omega⟩) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [w, Real.norm_eq_abs, sq_abs]
    have hu_norm : ‖liftCap hn w‖ = 1 := liftCap_norm hn (by linarith)
    have hu_cap : (⟨liftCap hn w, by simp [Metric.mem_sphere, dist_zero_right, hu_norm]⟩ :
        Metric.sphere (0 : E n) 1) ∈ upperCap hn := by
      show (1 / 2 : ℝ) ≤ liftCap hn w ⟨n - 1, by omega⟩
      rw [liftCap_last]
      have h14 : (1 / 4 : ℝ) ≤ 1 - ‖w‖ ^ 2 := by linarith
      calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt (1 - ‖w‖ ^ 2) := Real.sqrt_le_sqrt h14
    refine ⟨r, ⟨hr0, hr1⟩, liftCap hn w, ⟨⟨liftCap hn w, _⟩, hu_cap, rfl⟩, ?_⟩
    ext i
    simp only [coneMap, PiLp.smul_apply, smul_eq_mul, liftCap, WithLp.ofLp_toLp, hw_sq]
    split_ifs with hi
    · simp [w, r]
    · rfl
  · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    have hu_norm : ‖u.1‖ ^ 2 = 1 := by
      have : ‖u.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
      rw [this, one_pow]
    have hsum : (∑ j : Fin (n - 1), (u.1 ⟨j.1, by omega⟩) ^ 2) + (u.1 ⟨n - 1, by omega⟩) ^ 2 = 1 := by
      calc (∑ j : Fin (n - 1), (u.1 ⟨j.1, by omega⟩) ^ 2) + (u.1 ⟨n - 1, by omega⟩) ^ 2
          = ‖u.1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            have hfin : (Finset.univ : Finset (Fin n)) =
                insert ⟨n - 1, by omega⟩ (Finset.univ.image fun j : Fin (n - 1) => ⟨j.1, by omega⟩) := by
              ext ⟨i, hi⟩
              simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, Fin.mk.injEq, true_iff]
              by_cases h : i = n - 1
              · left; exact h
              · right; exact ⟨⟨i, by omega⟩, trivial, rfl⟩
            conv_rhs => rw [hfin]
            rw [Finset.sum_insert, Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by simpa using h)),
                add_comm]
            · simp [Real.norm_eq_abs, sq_abs]
            · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
              intro j h; have := congr_arg Fin.val h; dsimp at this; omega
        _ = 1 := hu_norm
    have hu_last : (1 / 2 : ℝ) ≤ u.1 ⟨n - 1, by omega⟩ := hu
    have hw_le : ∑ j : Fin (n - 1), (u.1 ⟨j.1, by omega⟩) ^ 2 ≤ 3 / 4 := by nlinarith
    let y : E n := WithLp.toLp 2 fun i : Fin n =>
      if h : i.1 < n - 1 then u.1 i else r
    have hy_last : y ⟨n - 1, by omega⟩ = r := by simp [y]
    refine ⟨y, ⟨?_, ?_, ?_⟩, ?_⟩
    · simpa [y] using hw_le
    · simpa [hy_last] using hr0
    · simpa [hy_last] using hr1
    · ext i
      simp only [coneMap, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, hy_last]
      by_cases hi : i.1 < n - 1
      · simp [y, hi]
      · simp only [hi, ↓reduceIte]
        have hi' : i = ⟨n - 1, by omega⟩ := by
          apply Fin.ext
          have h1 : i.1 < n := i.2
          have h2 : ¬ i.1 < n - 1 := hi
          show i.1 = n - 1
          omega
        rw [hi']
        have hsqrt : Real.sqrt (1 - ∑ j : Fin (n - 1), (u.1 ⟨j.1, by omega⟩) ^ 2) =
            u.1 ⟨n - 1, by omega⟩ := by
          rw [show 1 - ∑ j : Fin (n - 1), (u.1 ⟨j.1, by omega⟩) ^ 2 =
            (u.1 ⟨n - 1, by omega⟩) ^ 2 by linarith]
          exact Real.sqrt_sq (by linarith)
        have hsum_eq : (∑ j : Fin (n - 1), (y ⟨j.1, by omega⟩) ^ 2) =
            ∑ j : Fin (n - 1), (u.1 ⟨j.1, by omega⟩) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_; simp [y, j.2]
        rw [hsum_eq, hsqrt]

lemma norm_coneMap {n : ℕ} (hn : 1 ≤ n) {y : E n} (hy : y ∈ coneDomain hn) :
    ‖coneMap hn y‖ = y ⟨n - 1, by omega⟩ := by
  set w : E (n - 1) := WithLp.toLp 2 fun j : Fin (n - 1) => y ⟨j.1, by omega⟩
  have hw_sq : ‖w‖ ^ 2 = ∑ j : Fin (n - 1), (y ⟨j.1, by omega⟩) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [w, Real.norm_eq_abs, sq_abs]
  have heq : coneMap hn y = (y ⟨n - 1, by omega⟩) • liftCap hn w := by
    ext i
    simp only [coneMap, liftCap, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, hw_sq]
    split_ifs with hi
    · simp [w]
    · rfl
  rw [heq, norm_smul, Real.norm_of_nonneg hy.2.1.le, liftCap_norm hn (by linarith [hy.1]), mul_one]

lemma injOn_coneMap {n : ℕ} (hn : 1 ≤ n) : InjOn (coneMap hn) (coneDomain hn) := by
  intro y₁ hy₁ y₂ hy₂ heq
  have hr : y₁ ⟨n - 1, by omega⟩ = y₂ ⟨n - 1, by omega⟩ := by
    rw [← norm_coneMap hn hy₁, ← norm_coneMap hn hy₂, heq]
  ext ⟨i, hi⟩
  by_cases h : i < n - 1
  · have hcoord := congr_arg (fun z : E n => z ⟨i, hi⟩) heq
    simp only [coneMap, h, ↓reduceIte, WithLp.ofLp_toLp] at hcoord
    rw [hr] at hcoord
    exact mul_left_cancel₀ hy₂.2.1.ne' hcoord
  · have hi' : i = n - 1 := by omega
    subst hi'; exact hr

/-- Derivative of `coneMap` at `y ∈ coneDomain hn` and its exact determinant `y_{n-1}^{n-1} / √(1 - ‖w‖^2)`. -/
lemma hasFDerivAt_coneMap_and_det {n : ℕ} (hn : 1 ≤ n) {y : E n} (hy : y ∈ coneDomain hn) :
    ∃ f' : E n →L[ℝ] E n, HasFDerivAt (coneMap hn) f' y ∧
      f'.det = (y ⟨n - 1, by omega⟩) ^ (n - 1) /
        Real.sqrt (1 - ∑ j : Fin (n - 1), (y ⟨j.1, by omega⟩) ^ 2) := by
  set r := y ⟨n - 1, by omega⟩
  set wSq := ∑ j : Fin (n - 1), (y ⟨j.1, by omega⟩) ^ 2
  set s := Real.sqrt (1 - wSq)
  have h1w : 0 < 1 - wSq := by linarith [hy.1]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1w
  have hs_sq : s ^ 2 = 1 - wSq := Real.sq_sqrt h1w.le
  -- Coordinatewise Fréchet derivatives
  have hcoord : ∀ i : Fin n, HasFDerivAt (fun z : E n => coneMap hn z i)
      (if i.1 < n - 1 then
        r • (EuclideanSpace.proj (𝕜 := ℝ) i) + (y i) • (EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, by omega⟩ : Fin n))
      else
        s • (EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, by omega⟩ : Fin n)) +
        ∑ j : Fin (n - 1), (-r * y ⟨j.1, by omega⟩ / s) • (EuclideanSpace.proj (𝕜 := ℝ) (⟨j.1, by omega⟩ : Fin n))) y := by
    intro i
    change HasFDerivAt (fun z : E n =>
      if i.1 < n - 1 then z ⟨n - 1, by omega⟩ * z i
      else z ⟨n - 1, by omega⟩ * Real.sqrt (1 - ∑ j : Fin (n - 1), (z ⟨j.1, by omega⟩) ^ 2)) _ y
    split_ifs with hi
    · have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, by omega⟩ : Fin n)).hasFDerivAt (x := y)
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := y)
      have hm := h1.mul h2
      change HasFDerivAt (fun z : E n => z ⟨n - 1, by omega⟩ * z i) _ y at hm
      convert hm using 1
      ext v; simp [r]
    · have h_r := (EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, by omega⟩ : Fin n)).hasFDerivAt (x := y)
      have h_sum : HasFDerivAt (fun z : E n => ∑ j : Fin (n - 1), (z ⟨j.1, by omega⟩) ^ 2)
          (∑ j : Fin (n - 1), (2 * y ⟨j.1, by omega⟩) • (EuclideanSpace.proj (𝕜 := ℝ) (⟨j.1, by omega⟩ : Fin n))) y := by
        have hterm : ∀ j : Fin (n - 1), HasFDerivAt (fun z : E n => (z ⟨j.1, by omega⟩) ^ 2)
            ((2 * y ⟨j.1, by omega⟩) • (EuclideanSpace.proj (𝕜 := ℝ) (⟨j.1, by omega⟩ : Fin n))) y := by
          intro j
          have h := ((EuclideanSpace.proj (𝕜 := ℝ) (⟨j.1, by omega⟩ : Fin n)).hasFDerivAt (x := y)).pow 2
          change HasFDerivAt (fun z : E n => (z ⟨j.1, by omega⟩) ^ 2) _ y at h
          convert h using 1
          ext v; simp [Nat.cast_ofNat, pow_one, mul_comm]
        simpa using HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
      have h_sub : HasFDerivAt (fun z : E n => 1 - ∑ j : Fin (n - 1), (z ⟨j.1, by omega⟩) ^ 2)
          (-(∑ j : Fin (n - 1), (2 * y ⟨j.1, by omega⟩) • (EuclideanSpace.proj (𝕜 := ℝ) (⟨j.1, by omega⟩ : Fin n)))) y := by
        have hs := (hasFDerivAt_const (1 : ℝ) y).sub h_sum
        change HasFDerivAt (fun z : E n => 1 - ∑ j : Fin (n - 1), (z ⟨j.1, by omega⟩) ^ 2) _ y at hs
        simpa using hs
      have h_sqrt : HasFDerivAt Real.sqrt ((1 / (2 * s)) • ContinuousLinearMap.id ℝ ℝ) (1 - wSq) := by
        have hd := Real.hasDerivAt_sqrt h1w.ne'
        have hf := hd.hasFDerivAt
        convert hf using 1
        ext v; simp [s, one_div]
      have h_comp := h_sqrt.comp y h_sub
      have h_mul := h_r.mul h_comp
      change HasFDerivAt (fun z : E n =>
        z ⟨n - 1, by omega⟩ * Real.sqrt (1 - ∑ j : Fin (n - 1), (z ⟨j.1, by omega⟩) ^ 2)) _ y at h_mul
      convert h_mul using 1
      ext v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.neg_apply,
        PiLp.proj_apply, EuclideanSpace.proj, smul_eq_mul, Finset.mul_sum]
      rw [add_comm]
      congr 1
      simp only [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hs_pos.ne']
      ring
  -- Assemble the `E n →L[ℝ] E n` derivative via `EuclideanSpace.equiv`
  set f' : E n →L[ℝ] E n :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin n =>
        if i.1 < n - 1 then
          r • (EuclideanSpace.proj i) + (y i) • (EuclideanSpace.proj ⟨n - 1, by omega⟩)
        else
          s • (EuclideanSpace.proj ⟨n - 1, by omega⟩) +
          ∑ j : Fin (n - 1), (-r * y ⟨j.1, by omega⟩ / s) • (EuclideanSpace.proj ⟨j.1, by omega⟩))
  have hf' : HasFDerivAt (coneMap hn) f' y := by
    have hpi := hasFDerivAt_pi.mpr hcoord
    have hlin := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.hasFDerivAt
      (x := fun i : Fin n => coneMap hn y i)
    exact hlin.comp y hpi
  refine ⟨f', hf', ?_⟩
  -- Compute `f'.det` via the standard basis `b = EuclideanSpace.basisFun (Fin n) ℝ`
  -- and the lower-triangular elimination matrix `L`
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [show f'.det = LinearMap.det (f' : E n →ₗ[ℝ] E n) from rfl, ← LinearMap.det_toMatrix b.toBasis]
  set M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b.toBasis b.toBasis (f' : E n →ₗ[ℝ] E n)
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if i = j then 1
    else if i.1 = n - 1 ∧ j.1 < n - 1 then y j / s
    else 0
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    -- `OrderDual.toDual j < OrderDual.toDual i` means `i < j`
    change i < j at hij
    simp only [L, Matrix.of_apply, hij.ne, ↓reduceIte]
    split_ifs with h
    · omega
    · rfl
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_lowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [L]
  have hM_entry : ∀ i j : Fin n, M i j =
      if i.1 < n - 1 then
        (if j = i then r else 0) + (if j.1 = n - 1 then y i else 0)
      else
        (if j.1 = n - 1 then s else 0) + (if j.1 < n - 1 then -r * y j / s else 0) := by
    intro i j
    simp only [M, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
    change f' (EuclideanSpace.single j 1) i = _
    change (if i.1 < n - 1 then
        r • (EuclideanSpace.proj (𝕜 := ℝ) i) + (y i) • (EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, by omega⟩ : Fin n))
      else
        s • (EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, by omega⟩ : Fin n)) +
        ∑ k : Fin (n - 1), (-r * y ⟨k.1, by omega⟩ / s) • (EuclideanSpace.proj (𝕜 := ℝ) (⟨k.1, by omega⟩ : Fin n)))
      (EuclideanSpace.single j 1) = _
    by_cases hi : i.1 < n - 1
    · simp only [hi, ↓reduceIte, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, EuclideanSpace.single,
        PiLp.single_apply]
      have h1 : (if i = j then (1 : ℝ) else 0) = if j = i then 1 else 0 := by
        by_cases hij : j = i
        · subst hij; simp
        · have hij' : i ≠ j := Ne.symm hij; simp [hij, hij']
      have h2 : (if (⟨n - 1, by omega⟩ : Fin n) = j then (1 : ℝ) else 0) =
          if j.1 = n - 1 then 1 else 0 := by
        by_cases hj : j.1 = n - 1
        · have : j = ⟨n - 1, by omega⟩ := Fin.ext hj
          simp [this, hj]
        · have : (⟨n - 1, by omega⟩ : Fin n) ≠ j := fun h => hj (congr_arg Fin.val h).symm
          simp [this, hj]
      rw [h1, h2]; split_ifs <;> ring
    · simp only [hi, ↓reduceIte, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply]
      have h1 : s * (if (⟨n - 1, by omega⟩ : Fin n) = j then (1 : ℝ) else 0) =
          if j.1 = n - 1 then s else 0 := by
        by_cases hj : j.1 = n - 1
        · have : j = ⟨n - 1, by omega⟩ := Fin.ext hj
          simp [this, hj]
        · have : (⟨n - 1, by omega⟩ : Fin n) ≠ j := fun h => hj (congr_arg Fin.val h).symm
          simp [this, hj]
      have h2 : (∑ k : Fin (n - 1), -r * y ⟨k.1, by omega⟩ / s *
          if (⟨k.1, by omega⟩ : Fin n) = j then 1 else 0) =
          if j.1 < n - 1 then -r * y j / s else 0 := by
        split_ifs with hj
        · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
          · simp
          · intro k _ hk
            have : (⟨k.1, by omega⟩ : Fin n) ≠ j := by
              intro heq; exact hk (Fin.ext (by have := congr_arg Fin.val heq; exact this))
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · refine Finset.sum_eq_zero fun k _ => ?_
          have : (⟨k.1, by omega⟩ : Fin n) ≠ j := by
            intro heq; have := congr_arg Fin.val heq; dsimp at this; omega
          simp [this]
      rw [h1, h2]
  have hLM_tri : (L * M).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    rw [Matrix.mul_apply]
    by_cases hi : i.1 < n - 1
    · rw [Finset.sum_eq_single i]
      · simp only [L, Matrix.of_apply, ↓reduceIte, one_mul, hM_entry i j, hi]
        have hj1 : j ≠ i := hij.ne
        have hj2 : ¬ j.1 = n - 1 := by omega
        simp [hj1, hj2]
      · intro k _ hk
        have : L i k = 0 := by
          simp only [L, Matrix.of_apply, hk.symm, ↓reduceIte]
          split_ifs with h
          · exfalso; omega
          · rfl
        rw [this, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hi' : i.1 = n - 1 := by omega
      have hj : j.1 < n - 1 := by omega
      have hne : i ≠ j := hij.ne'
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hterm_i : L i i * M i j = -r * y j / s := by
        simp only [L, Matrix.of_apply, ↓reduceIte, one_mul, hM_entry i j, hi, hj,
          show ¬ j.1 = n - 1 by omega, zero_add]
      have hrest : ∑ k ∈ Finset.univ.erase i, L i k * M k j = r * y j / s := by
        rw [Finset.sum_eq_single j]
        · have hj_ne : i ≠ j := hne
          have hLij : L i j = y j / s := by
            simp only [L, Matrix.of_apply, hj_ne, ↓reduceIte, hi', hj, and_self]
          have hMjj : M j j = r := by
            simp only [hM_entry j j, hj, ↓reduceIte, show ¬ j.1 = n - 1 by omega, add_zero]
          rw [hLij, hMjj]; ring
        · intro k hk hkj
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          have hk_lt : k.1 < n - 1 := by omega
          have hMkj : M k j = 0 := by
            simp only [hM_entry k j, hk_lt, ↓reduceIte, hkj.symm, show ¬ j.1 = n - 1 by omega,
              add_zero]
          rw [hMkj, mul_zero]
        · intro h; exfalso; exact h (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
      rw [hterm_i, hrest]; ring
  have hLM_diag : ∀ i : Fin n, (L * M) i i = if i.1 < n - 1 then r else 1 / s := by
    intro i
    rw [Matrix.mul_apply]
    by_cases hi : i.1 < n - 1
    · rw [Finset.sum_eq_single i]
      · simp only [L, Matrix.of_apply, ↓reduceIte, one_mul, hM_entry i i, hi,
          show ¬ i.1 = n - 1 by omega, add_zero]
      · intro k _ hk
        have : L i k = 0 := by
          simp only [L, Matrix.of_apply, hk.symm, ↓reduceIte]
          split_ifs with h
          · exfalso; omega
          · rfl
        rw [this, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hi' : i.1 = n - 1 := by omega
      simp only [hi, ↓reduceIte]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hterm_i : L i i * M i i = s := by
        simp [L, Matrix.of_apply, hM_entry i i, hi, hi']
      have hrest : ∑ k ∈ Finset.univ.erase i, L i k * M k i = wSq / s := by
        have hbij : Finset.univ.erase i =
            Finset.univ.image (fun j : Fin (n - 1) => (⟨j.1, by omega⟩ : Fin n)) := by
          ext ⟨k, hk⟩
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, Fin.mk.injEq]
          constructor
          · intro hki
            have hne : k ≠ n - 1 := fun h => hki (Fin.ext (by show k = i.1; omega))
            exact ⟨⟨k, by omega⟩, trivial, rfl⟩
          · rintro ⟨j, _, rfl⟩ hki
            have := congr_arg Fin.val hki; dsimp at this; omega
        rw [hbij, Finset.sum_image (by intro a _ b _ h; exact Fin.ext (by simpa using h))]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hne : i ≠ ⟨j.1, by omega⟩ := by intro h; have := congr_arg Fin.val h; dsimp at this; omega
        have hLik : L i ⟨j.1, by omega⟩ = y ⟨j.1, by omega⟩ / s := by
          simp only [L, Matrix.of_apply, hne, ↓reduceIte, hi', j.2, and_self]
        have hMki : M ⟨j.1, by omega⟩ i = y ⟨j.1, by omega⟩ := by
          simp only [hM_entry ⟨j.1, by omega⟩ i, j.2, ↓reduceIte, hne, hi', zero_add]
        rw [hLik, hMki]; ring
      rw [hterm_i, hrest]
      field_simp [hs_pos.ne']
      linarith [hs_sq]
  have hLM_det : (L * M).det = r ^ (n - 1) / s := by
    rw [Matrix.det_of_upperTriangular hLM_tri]
    have hfin : (Finset.univ : Finset (Fin n)) =
        insert ⟨n - 1, by omega⟩ (Finset.univ.image fun j : Fin (n - 1) => ⟨j.1, by omega⟩) := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, Fin.mk.injEq, true_iff]
      by_cases h : i = n - 1
      · left; exact h
      · right; exact ⟨⟨i, by omega⟩, trivial, rfl⟩
    rw [hfin, Finset.prod_insert,
        Finset.prod_image (by intro a _ b _ h; exact Fin.ext (by simpa using h))]
    · have h1 : (L * M) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 1 / s := by
        rw [hLM_diag]; simp
      have h2 : ∀ j : Fin (n - 1), (L * M) ⟨j.1, by omega⟩ ⟨j.1, by omega⟩ = r := by
        intro j; rw [hLM_diag]; simp [j.2]
      rw [h1, Finset.prod_congr rfl fun j _ => h2 j, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      ring
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j h; have := congr_arg Fin.val h; dsimp at this; omega
  calc M.det = L.det * M.det := by rw [hL_det, one_mul]
    _ = (L * M).det := (Matrix.det_mul L M).symm
    _ = r ^ (n - 1) / s := hLM_det

/-- **Spherical cap Jacobian formula:** for any continuous function `g : E n → ℝ`,
`∫_{u ∈ C} g(u) d(volume.toSphere)(u) = ∫_{|w| ≤ √3/2} (1 - ‖w‖^2)^{-1/2} g(w, √(1 - ‖w‖^2)) dw`. -/
theorem integral_toSphere_upperCap {n : ℕ} (hn : 1 ≤ n)
    {g : E n → ℝ} (hg : ContinuousOn g (Metric.sphere 0 1)) :
    ∫ u in upperCap hn, g u.1 ∂(volume : Measure (E n)).toSphere =
      ∫ w in Metric.closedBall (0 : E (n - 1)) (Real.sqrt 3 / 2),
        (1 / Real.sqrt (1 - ‖w‖ ^ 2)) * g (liftCap hn w) := by
  haveI : Nontrivial (E n) := by
    have : 0 < Module.finrank ℝ (E n) := by rw [finrank_euclideanSpace_fin]; omega
    exact Module.nontrivial_of_finrank_pos this
  -- Compare `∫ x in Ioo 0 1 • cap, g (‖x‖⁻¹ • x)` in two ways!
  -- Way 1: polar coordinates (`measurePreserving_homeomorphUnitSphereProd`)
  have hway1 : ∫ x in Ioo (0 : ℝ) 1 • ((↑) '' upperCap hn), g (‖x‖⁻¹ • x) =
      ((1 : ℝ) / n) * ∫ u in upperCap hn, g u.1 ∂(volume : Measure (E n)).toSphere := by
    have hcone : Ioo (0 : ℝ) 1 • ((↑) '' upperCap hn) =
        ((Subtype.val : ({0}ᶜ : Set (E n)) → E n) ''
          (homeomorphUnitSphereProd (E n) ⁻¹' (upperCap hn ×ˢ Iio ⟨1, mem_Ioi.mpr zero_lt_one⟩))) :=
      Ioo_smul_sphere_eq_preimage (upperCap hn)
    rw [hcone]
    have hmp := (volume : Measure (E n)).measurePreserving_homeomorphUnitSphereProd
    have hemb_sub : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set (E n)) → E n) :=
      MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl
    have h1 : ∫ x in ((Subtype.val : ({0}ᶜ : Set (E n)) → E n) '' (homeomorphUnitSphereProd (E n) ⁻¹'
        (upperCap hn ×ˢ Iio ⟨1, mem_Ioi.mpr zero_lt_one⟩))), g (‖x‖⁻¹ • x) =
        ∫ x in homeomorphUnitSphereProd (E n) ⁻¹' (upperCap hn ×ˢ Iio ⟨1, mem_Ioi.mpr zero_lt_one⟩),
          g (‖x.1‖⁻¹ • x.1) ∂((volume : Measure (E n)).comap Subtype.val) := by
      rw [← Measure.restrict_restrict_of_subset (t := ({0}ᶜ : Set (E n))) (by rintro _ ⟨x, _, rfl⟩; exact x.2),
          ← map_comap_subtype_coe (measurableSet_singleton _).compl,
          hemb_sub.setIntegral_map, Set.preimage_image_eq _ Subtype.val_injective]
    rw [h1]
    have h2 := hmp.setIntegral_preimage_emb (homeomorphUnitSphereProd (E n)).measurableEmbedding
      (fun p : Metric.sphere (0 : E n) 1 × Ioi (0 : ℝ) => g p.1.1)
      (upperCap hn ×ˢ Iio ⟨1, mem_Ioi.mpr zero_lt_one⟩)
    have hcomp : ∀ x : ({0}ᶜ : Set (E n)),
        g ((homeomorphUnitSphereProd (E n) x).1.1) = g (‖x.1‖⁻¹ • x.1) := by
      intro x; simp [homeomorphUnitSphereProd]
    simp_rw [hcomp] at h2
    rw [h2, ← Measure.prod_restrict]
    have hmul := MeasureTheory.integral_prod_mul
      (μ := (volume : Measure (E n)).toSphere.restrict (upperCap hn))
      (ν := (Measure.volumeIoiPow (Module.finrank ℝ (E n) - 1)).restrict (Iio ⟨1, mem_Ioi.mpr zero_lt_one⟩))
      (f := fun u : Metric.sphere (0 : E n) 1 => g u.1)
      (g := fun _ : Ioi (0 : ℝ) => (1 : ℝ))
    have hprod_eq : (∫ y : Metric.sphere (0 : E n) 1 × Ioi (0 : ℝ), g y.1.1
          ∂((volume : Measure (E n)).toSphere.restrict (upperCap hn)).prod
            ((Measure.volumeIoiPow (Module.finrank ℝ (E n) - 1)).restrict (Iio ⟨1, mem_Ioi.mpr zero_lt_one⟩))) =
        (∫ y : Metric.sphere (0 : E n) 1 × Ioi (0 : ℝ), g y.1.1 * (1 : ℝ)
          ∂((volume : Measure (E n)).toSphere.restrict (upperCap hn)).prod
            ((Measure.volumeIoiPow (Module.finrank ℝ (E n) - 1)).restrict (Iio ⟨1, mem_Ioi.mpr zero_lt_one⟩))) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun _ => (mul_one _).symm)
    rw [hprod_eq, hmul]
    simp only [integral_const, smul_eq_mul, mul_one]
    rw [Measure.real, Measure.restrict_apply_univ, Measure.volumeIoiPow_apply_Iio,
        finrank_euclideanSpace_fin,
        show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel hn,
        show (⟨1, mem_Ioi.mpr zero_lt_one⟩ : Ioi (0 : ℝ)).1 = 1 from rfl,
        one_pow, ENNReal.toReal_ofReal (by positivity), mul_comm]
  -- Way 2: change of variables via `coneMap hn`
  have hway2 : ∫ x in Ioo (0 : ℝ) 1 • ((↑) '' upperCap hn), g (‖x‖⁻¹ • x) =
      ((1 : ℝ) / n) * ∫ w in Metric.closedBall (0 : E (n - 1)) (Real.sqrt 3 / 2),
        (1 / Real.sqrt (1 - ‖w‖ ^ 2)) * g (liftCap hn w) := by
    rw [← coneMap_image_coneDomain hn]
    -- Define `f' : E n → (E n →L[ℝ] E n)` using `Classical.choose`
    classical
    let f' : E n → (E n →L[ℝ] E n) := fun y =>
      if hy : y ∈ coneDomain hn then Classical.choose (hasFDerivAt_coneMap_and_det hn hy)
      else 0
    have hf'_within : ∀ y ∈ coneDomain hn, HasFDerivWithinAt (coneMap hn) (f' y) (coneDomain hn) y := by
      intro y hy
      simp only [f', hy, ↓reduceDIte]
      exact (Classical.choose_spec (hasFDerivAt_coneMap_and_det hn hy)).1.hasFDerivWithinAt
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_coneDomain hn)
      hf'_within (injOn_coneMap hn)]
    -- Rewrite the integrand on `coneDomain hn`
    have hcongr : ∀ y ∈ coneDomain hn,
        |(f' y).det| • g (‖coneMap hn y‖⁻¹ • coneMap hn y) =
        (y ⟨n - 1, by omega⟩) ^ (n - 1) *
          ((1 / Real.sqrt (1 - ‖WithLp.toLp 2 (fun j : Fin (n - 1) => y ⟨j.1, by omega⟩)‖ ^ 2)) *
            g (liftCap hn (WithLp.toLp 2 fun j : Fin (n - 1) => y ⟨j.1, by omega⟩))) := by
      intro y hy
      simp only [f', hy, ↓reduceDIte, smul_eq_mul]
      have hdet := (Classical.choose_spec (hasFDerivAt_coneMap_and_det hn hy)).2
      set w : E (n - 1) := WithLp.toLp 2 fun j : Fin (n - 1) => y ⟨j.1, by omega⟩
      have hw_sq : ‖w‖ ^ 2 = ∑ j : Fin (n - 1), (y ⟨j.1, by omega⟩) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [w, Real.norm_eq_abs, sq_abs]
      have h1w : 0 < 1 - ‖w‖ ^ 2 := by linarith [hy.1]
      have hdet_pos : 0 ≤ (y ⟨n - 1, by omega⟩) ^ (n - 1) /
          Real.sqrt (1 - ∑ j : Fin (n - 1), (y ⟨j.1, by omega⟩) ^ 2) :=
        div_nonneg (pow_nonneg hy.2.1.le _) (Real.sqrt_nonneg _)
      rw [hdet, abs_of_nonneg hdet_pos, ← hw_sq, norm_coneMap hn hy]
      have hlift : (y ⟨n - 1, by omega⟩)⁻¹ • coneMap hn y = liftCap hn w := by
        ext i
        simp only [coneMap, liftCap, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, hw_sq]
        split_ifs with hi
        · rw [← mul_assoc, inv_mul_cancel₀ hy.2.1.ne', one_mul]
        · rw [← mul_assoc, inv_mul_cancel₀ hy.2.1.ne', one_mul]
      rw [hlift]; ring
    rw [setIntegral_congr_fun (measurableSet_coneDomain hn) hcongr]
    -- Pull back via `measurePreserving_splitLast` to `closedBall 0 (√3/2) ×ˢ Ioo 0 1`
    set e : E n → E (n - 1) × ℝ := fun y =>
      (WithLp.toLp 2 (fun j : Fin (n - 1) => y ⟨j.1, by omega⟩), y ⟨n - 1, by omega⟩)
    have hemb : MeasurableEmbedding e := by
      have : e = (WithLp.prodContinuousLinearEquiv 2 ℝ (E (n - 1)) ℝ) ∘ (splitLastEquiv hn) := rfl
      rw [this]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ (E (n - 1)) ℝ).toHomeomorph.measurableEmbedding.comp
        (splitLastEquiv hn).toHomeomorph.measurableEmbedding
    have hpre : coneDomain hn = e ⁻¹' (Metric.closedBall (0 : E (n - 1)) (Real.sqrt 3 / 2) ×ˢ Ioo 0 1) := by
      ext y
      simp only [coneDomain, e, mem_preimage, mem_prod, Metric.mem_closedBall, dist_zero_right,
        mem_Ioo, mem_setOf_eq]
      have hnorm : ‖(WithLp.toLp 2 (fun j : Fin (n - 1) => y ⟨j.1, by omega⟩) : E (n - 1))‖ ≤
          Real.sqrt 3 / 2 ↔ (∑ j : Fin (n - 1), (y ⟨j.1, by omega⟩) ^ 2) ≤ 3 / 4 := by
        have hsq : ‖(WithLp.toLp 2 (fun j : Fin (n - 1) => y ⟨j.1, by omega⟩) : E (n - 1))‖ ^ 2 =
            ∑ j : Fin (n - 1), (y ⟨j.1, by omega⟩) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        constructor
        · intro h
          have : ‖(WithLp.toLp 2 (fun j : Fin (n - 1) => y ⟨j.1, by omega⟩) : E (n - 1))‖ ^ 2 ≤
              (Real.sqrt 3 / 2) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin (n - 1) => y ⟨j.1, by omega⟩) : E (n - 1))]) h
          rw [hsq] at this
          have h34 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          linarith
        · intro h
          have h34 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          have : ‖(WithLp.toLp 2 (fun j : Fin (n - 1) => y ⟨j.1, by omega⟩) : E (n - 1))‖ ^ 2 ≤
              (Real.sqrt 3 / 2) ^ 2 := by linarith
          exact le_of_sq_le_sq this (by positivity)
      rw [hnorm]
    rw [hpre]
    have hcomp_int := (measurePreserving_splitLast hn).setIntegral_preimage_emb hemb
      (fun p : E (n - 1) × ℝ => p.2 ^ (n - 1) * ((1 / Real.sqrt (1 - ‖p.1‖ ^ 2)) * g (liftCap hn p.1)))
      (Metric.closedBall (0 : E (n - 1)) (Real.sqrt 3 / 2) ×ˢ Ioo 0 1)
    rw [hcomp_int, ← Measure.prod_restrict]
    have hmul := MeasureTheory.integral_prod_mul
      (μ := (volume : Measure (E (n - 1))).restrict (Metric.closedBall 0 (Real.sqrt 3 / 2)))
      (ν := (volume : Measure ℝ).restrict (Ioo 0 1))
      (f := fun w : E (n - 1) => (1 / Real.sqrt (1 - ‖w‖ ^ 2)) * g (liftCap hn w))
      (g := fun r : ℝ => r ^ (n - 1))
    have hcomm : (∫ p : E (n - 1) × ℝ,
          p.2 ^ (n - 1) * ((1 / Real.sqrt (1 - ‖p.1‖ ^ 2)) * g (liftCap hn p.1))
          ∂((volume.restrict (Metric.closedBall 0 (Real.sqrt 3 / 2))).prod (volume.restrict (Ioo 0 1)))) =
        (∫ p : E (n - 1) × ℝ,
          ((1 / Real.sqrt (1 - ‖p.1‖ ^ 2)) * g (liftCap hn p.1)) * p.2 ^ (n - 1)
          ∂((volume.restrict (Metric.closedBall 0 (Real.sqrt 3 / 2))).prod (volume.restrict (Ioo 0 1)))) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => mul_comm _ _)
    rw [hcomm, hmul, mul_comm]
    congr 1
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow]
    have hn_eq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hn
    rw [one_pow, zero_pow (by omega), sub_zero, hn_eq]
  have hn_pos : (0 : ℝ) < (1 : ℝ) / n := by positivity
  exact mul_left_cancel₀ hn_pos.ne' (hway1.symm.trans hway2)

/-! ### 3. Uniform Spherical Laplace Asymptotic \eqref{eq:angular} -/

/-- The normalized spherical Laplace error `η_ψ(ℓ, v)` from \eqref{eq:angular}:
`∫_{S^{n-1}} e^{-ℓ(1 - u · v)} ψ(Au) d(volume.toSphere)(u) = (2π / ℓ)^p (ψ(Av) + η_ψ(ℓ, v))`,
where `p = (n - 1) / 2`. -/
noncomputable def sphereLaplaceEta (n : ℕ) (A : ℝ) (ψ : E n → ℝ) (ℓ : ℝ) (v : E n) : ℝ :=
  (ℓ / (2 * Real.pi)) ^ (((n - 1 : ℕ) : ℝ) / 2) *
    (∫ u : Metric.sphere (0 : E n) 1,
      Real.exp (-ℓ * (1 - inner ℝ u.1 v)) * ψ (A • u.1)
      ∂(volume : Measure (E n)).toSphere) - ψ (A • v)

/-- Exact identity \eqref{eq:angular} in terms of `volume.toSphere`. -/
lemma integral_toSphere_laplace_eq {n : ℕ} {A : ℝ} (ψ : E n → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (v : E n) :
    ∫ u : Metric.sphere (0 : E n) 1,
      Real.exp (-ℓ * (1 - inner ℝ u.1 v)) * ψ (A • u.1)
      ∂(volume : Measure (E n)).toSphere =
    (2 * Real.pi / ℓ) ^ (((n - 1 : ℕ) : ℝ) / 2) * (ψ (A • v) + sphereLaplaceEta n A ψ ℓ v) := by
  unfold sphereLaplaceEta
  rw [add_sub_cancel, ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  have h1 : (2 * Real.pi / ℓ) * (ℓ / (2 * Real.pi)) = 1 := by field_simp [hℓ.ne', Real.pi_ne_zero]
  rw [h1, Real.one_rpow, one_mul]

/-- The tail supremum `ε_ψ(ℓ₀) = sup_{ℓ ≥ ℓ₀, v ∈ S^{n-1}} |η_ψ(ℓ, v)|`. -/
noncomputable def sphereLaplaceEps (n : ℕ) (A : ℝ) (ψ : E n → ℝ) (ℓ₀ : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ ℓ ≥ ℓ₀, ∃ v : Metric.sphere (0 : E n) 1, r = |sphereLaplaceEta n A ψ ℓ v| }

/-- Elementary inequality: for `0 ≤ t ≤ 3/4`, `1 - √(1 - t) ≥ t / 2`. -/
lemma one_sub_sqrt_one_sub_ge_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ 1 - Real.sqrt (1 - t) := by
  have hsq : Real.sqrt (1 - t) ≤ 1 := by
    calc Real.sqrt (1 - t) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hprod : (1 - Real.sqrt (1 - t)) * (1 + Real.sqrt (1 - t)) = t := by
    have : (1 - Real.sqrt (1 - t)) * (1 + Real.sqrt (1 - t)) = 1 - (Real.sqrt (1 - t)) ^ 2 := by ring
    rw [this, Real.sq_sqrt (by linarith)]; ring
  have hpos : 0 < 1 + Real.sqrt (1 - t) := by linarith [Real.sqrt_nonneg (1 - t)]
  have hle2 : 1 + Real.sqrt (1 - t) ≤ 2 := by linarith
  nlinarith

/-- Elementary cap-kernel domination: for `ℓ > 0`, `0 ≤ x`, and `x / ℓ ≤ 3 / 4`,
`exp(-ℓ (1 - √(1 - x/ℓ))) / √(1 - x/ℓ) ≤ 2 exp(-x / 2)`. -/
lemma exp_cap_div_sqrt_le {ℓ x : ℝ} (hℓ : 0 < ℓ) (hx0 : 0 ≤ x) (hx : x / ℓ ≤ 3 / 4) :
    Real.exp (-ℓ * (1 - Real.sqrt (1 - x / ℓ))) / Real.sqrt (1 - x / ℓ) ≤ 2 * Real.exp (-x / 2) := by
  have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - x / ℓ) := by
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (1 - x / ℓ) := Real.sqrt_le_sqrt (by linarith)
  have hexp_le : Real.exp (-ℓ * (1 - Real.sqrt (1 - x / ℓ))) ≤ Real.exp (-x / 2) := by
    have h1 := one_sub_sqrt_one_sub_ge_half (div_nonneg hx0 hℓ.le) (by linarith)
    exact Real.exp_le_exp.mpr (by
      have h2 : ℓ * (x / ℓ / 2) ≤ ℓ * (1 - Real.sqrt (1 - x / ℓ)) :=
        mul_le_mul_of_nonneg_left h1 hℓ.le
      have h3 : ℓ * (x / ℓ / 2) = x / 2 := by field_simp [hℓ.ne']
      linarith)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [Real.exp_pos (-x / 2)]

/-- Elementary distance bound on the upper cap: `‖liftCap w - eLast‖ ≤ 2 * ‖w‖` for `‖w‖ ≤ √3/2`. -/
lemma norm_liftCap_sub_eLast_le {n : ℕ} (hn : 1 ≤ n) {w : E (n - 1)}
    (hw : ‖w‖ ≤ Real.sqrt 3 / 2) :
    ‖liftCap hn w - eLast hn‖ ≤ 2 * ‖w‖ := by
  have hw_sq : ‖w‖ ^ 2 ≤ 3 / 4 := by
    have h34 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have := sq_le_sq' (by linarith [norm_nonneg w]) hw
    linarith
  have hnorm_sq : ‖liftCap hn w - eLast hn‖ ^ 2 = 2 * (1 - Real.sqrt (1 - ‖w‖ ^ 2)) := by
    rw [norm_sub_sq_real, liftCap_norm hn (by linarith), norm_eLast hn]
    have hinner : inner ℝ (liftCap hn w) (eLast hn) = Real.sqrt (1 - ‖w‖ ^ 2) := by
      unfold eLast
      rw [real_inner_comm, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul,
          liftCap_last]
    rw [hinner]; ring
  have h1 : 1 - Real.sqrt (1 - ‖w‖ ^ 2) ≤ ‖w‖ ^ 2 := by
    have h2 := Real.sqrt_nonneg (1 - ‖w‖ ^ 2)
    have hprod : (1 - Real.sqrt (1 - ‖w‖ ^ 2)) * (1 + Real.sqrt (1 - ‖w‖ ^ 2)) = ‖w‖ ^ 2 := by
      have : (1 - Real.sqrt (1 - ‖w‖ ^ 2)) * (1 + Real.sqrt (1 - ‖w‖ ^ 2)) =
          1 - (Real.sqrt (1 - ‖w‖ ^ 2)) ^ 2 := by ring
      rw [this, Real.sq_sqrt (by linarith)]; ring
    nlinarith
  have hsq_le : ‖liftCap hn w - eLast hn‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
    rw [hnorm_sq]; nlinarith [sq_nonneg ‖w‖]
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- Uniform bound on `|sphereLaplaceEta n A ψ ℓ v|` for `ℓ ≥ ℓ₀ > 0` and `v ∈ S^{n-1}`. -/
lemma sphereLaplaceEta_uniform_bound {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 < A)
    {ψ : E n → ℝ} (hψ : ContinuousOn ψ (Metric.sphere 0 A)) {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) :
    ∃ B : ℝ, ∀ ℓ ≥ ℓ₀, ∀ v : Metric.sphere (0 : E n) 1,
      |sphereLaplaceEta n A ψ ℓ v| ≤ B := by
  have hcomp : IsCompact (Metric.sphere (0 : E n) A) := isCompact_sphere 0 A
  have hne : (Metric.sphere (0 : E n) A).Nonempty :=
    ⟨A • eLast hn, by simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, norm_eLast hn]⟩
  rcases hcomp.exists_bound_of_continuousOn hψ with ⟨M, hM⟩
  have hM_nn : 0 ≤ M := by
    rcases hne with ⟨x, hx⟩
    exact le_trans (norm_nonneg (ψ x)) (hM x hx)
  -- `ℓ^p * e^{-ℓ/2}` is bounded on `[ℓ₀, ∞)`
  set p : ℝ := ((n - 1 : ℕ) : ℝ) / 2
  have hdecay : Tendsto (fun ℓ : ℝ => (ℓ / (2 * Real.pi)) ^ p * Real.exp (-ℓ / 2)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ p * Real.exp (-t)) atTop (nhds 0) := by
      have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 1 zero_lt_one
      simpa using this
    have h2 : Tendsto (fun ℓ : ℝ => (ℓ / 2) ^ p * Real.exp (-(ℓ / 2))) atTop (nhds 0) :=
      h1.comp (Tendsto.atTop_div_const zero_lt_two tendsto_id)
    have h3 : (fun ℓ : ℝ => (ℓ / (2 * Real.pi)) ^ p * Real.exp (-ℓ / 2)) =ᶠ[atTop]
        fun ℓ : ℝ => (Real.pi⁻¹) ^ p * ((ℓ / 2) ^ p * Real.exp (-(ℓ / 2))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
      rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 2; · field_simp [Real.pi_ne_zero]
      · ring
    simpa using (h2.const_mul ((Real.pi⁻¹) ^ p)).congr' h3.symm
  -- So there exists `C₁` bounding `(ℓ / (2π))^p * e^{-ℓ/2}` for all `ℓ ≥ ℓ₀`
  rcases Metric.tendsto_atTop.mp hdecay 1 zero_lt_one with ⟨L₁, hL₁⟩
  have hcont_d : ContinuousOn (fun ℓ : ℝ => (ℓ / (2 * Real.pi)) ^ p * Real.exp (-ℓ / 2))
      (Icc ℓ₀ (max ℓ₀ L₁)) := by
    refine ContinuousOn.mul ?_ (by fun_prop)
    refine ContinuousOn.rpow_const (by fun_prop) fun ℓ hℓ => Or.inl ?_
    exact (div_pos (lt_of_lt_of_le hℓ₀ hℓ.1) (by positivity)).ne'
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont_d with ⟨C₁, hC₁⟩
  have hC_tail : ∀ ℓ ≥ ℓ₀, (ℓ / (2 * Real.pi)) ^ p * Real.exp (-ℓ / 2) ≤ max C₁ 1 := by
    intro ℓ hℓ
    by_cases hle : ℓ ≤ max ℓ₀ L₁
    · exact le_trans (le_abs_self _) (le_trans (by simpa [Real.norm_eq_abs] using hC₁ ℓ ⟨hℓ, hle⟩) (le_max_left _ _))
    · push Not at hle
      have hℓpos : 0 < ℓ := lt_of_lt_of_le hℓ₀ hℓ
      have h := hL₁ ℓ (le_trans (le_max_right _ _) hle.le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact le_trans h.le (le_max_right _ _)
  refine ⟨M * ValidSet.sphereArea n * max C₁ 1 + 2 * M + M, fun ℓ hℓ v => ?_⟩
  have hℓpos : 0 < ℓ := lt_of_lt_of_le hℓ₀ hℓ
  have hv_norm : ‖v.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using v.2
  rcases exists_linearIsometryEquiv_eLast_eq hn hv_norm with ⟨O, hOe⟩
  -- Substitute `u = O ũ`
  have hrot : (∫ u : Metric.sphere (0 : E n) 1,
      Real.exp (-ℓ * (1 - inner ℝ u.1 v.1)) * ψ (A • u.1)
      ∂(volume : Measure (E n)).toSphere) =
      ∫ u : Metric.sphere (0 : E n) 1,
        Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
        ∂(volume : Measure (E n)).toSphere := by
    rw [← integral_toSphere_comp_linearIsometryEquiv O
      (fun z : E n => Real.exp (-ℓ * (1 - inner ℝ z v.1)) * ψ (A • z))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    have hinner : inner ℝ (O u.1) v.1 = u.1 ⟨n - 1, by omega⟩ := by
      simp [← hOe, O.inner_map_map, eLast, EuclideanSpace.inner_single_right]
    simp only [hinner]
  -- Split into `upperCap hn` and `(upperCap hn)ᶜ`
  have hint_full : Integrable (fun u : Metric.sphere (0 : E n) 1 =>
      Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1))
      (volume : Measure (E n)).toSphere := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have h1 : Continuous (fun u : Metric.sphere (0 : E n) 1 =>
        Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩))) := by
      have hcoord : Continuous (fun u : Metric.sphere (0 : E n) 1 => u.1 ⟨n - 1, by omega⟩) :=
        (EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).continuous.comp continuous_subtype_val
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub hcoord))
    have h2 : Continuous (fun u : Metric.sphere (0 : E n) 1 => ψ (A • O u.1)) := by
      refine hψ.comp_continuous (by fun_prop) fun u => ?_
      simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, O.norm_map,
        show ‖u.1‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using u.2]
    exact h1.mul h2
  have hsplit : (∫ u : Metric.sphere (0 : E n) 1,
      Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
      ∂(volume : Measure (E n)).toSphere) =
      (∫ u in upperCap hn, Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
        ∂(volume : Measure (E n)).toSphere) +
      (∫ u in (upperCap hn)ᶜ, Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
        ∂(volume : Measure (E n)).toSphere) :=
    (integral_add_compl (measurableSet_upperCap hn) hint_full).symm
  -- Bound the complement integral
  have hcompl_bd : |∫ u in (upperCap hn)ᶜ,
      Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
      ∂(volume : Measure (E n)).toSphere| ≤ M * ValidSet.sphereArea n * Real.exp (-ℓ / 2) := by
    calc |∫ u in (upperCap hn)ᶜ,
            Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
            ∂(volume : Measure (E n)).toSphere|
        ≤ ∫ u in (upperCap hn)ᶜ,
            |Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)|
            ∂(volume : Measure (E n)).toSphere := abs_integral_le_integral_abs
      _ ≤ ∫ _ in (upperCap hn)ᶜ, (M * Real.exp (-ℓ / 2))
            ∂(volume : Measure (E n)).toSphere := by
          refine setIntegral_mono_on hint_full.integrableOn.abs
            (integrable_const _).integrableOn (measurableSet_upperCap hn).compl fun u hu => ?_
          have hu_lt : u.1 ⟨n - 1, by omega⟩ < 1 / 2 := not_le.mp hu
          have hexp : Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) ≤ Real.exp (-ℓ / 2) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hψ_bd : |ψ (A • O u.1)| ≤ M := by
            have hmem : A • O u.1 ∈ Metric.sphere (0 : E n) A := by
              simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, O.norm_map,
                show ‖u.1‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using u.2]
            simpa [Real.norm_eq_abs] using hM _ hmem
          rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, mul_comm M]
          exact mul_le_mul hexp hψ_bd (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ M * ValidSet.sphereArea n * Real.exp (-ℓ / 2) := by
          rw [setIntegral_const, smul_eq_mul]
          have hmeas_le : (volume : Measure (E n)).toSphere.real (upperCap hn)ᶜ ≤ ValidSet.sphereArea n :=
            measureReal_mono (subset_univ _)
          have h1 : (volume : Measure (E n)).toSphere.real (upperCap hn)ᶜ * (M * Real.exp (-ℓ / 2)) ≤
              ValidSet.sphereArea n * (M * Real.exp (-ℓ / 2)) :=
            mul_le_mul_of_nonneg_right hmeas_le (by positivity)
          linarith
  -- Bound the cap integral via `integral_toSphere_upperCap`
  have hcap_bd : (ℓ / (2 * Real.pi)) ^ p * |∫ u in upperCap hn,
      Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
      ∂(volume : Measure (E n)).toSphere| ≤ 2 * M := by
    have hg_cont : ContinuousOn (fun z : E n =>
        Real.exp (-ℓ * (1 - z ⟨n - 1, by omega⟩)) * ψ (A • O z)) (Metric.sphere 0 1) := by
      refine ContinuousOn.mul ?_ ?_
      · exact (Continuous.continuousOn (by
          have hcoord : Continuous (fun z : E n => z ⟨n - 1, by omega⟩) :=
            (EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).continuous
          exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub hcoord))))
      · refine hψ.comp (by fun_prop) fun z hz => ?_
        simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, O.norm_map,
          show ‖z‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using hz]
    rw [integral_toSphere_upperCap hn hg_cont]
    have hdom_int : Integrable (fun w : E (n - 1) =>
        2 * M * Real.exp (-ℓ * ‖w‖ ^ 2 / 2)) (volume : Measure (E (n - 1))) := by
      have h := ValidSet.integrable_exp_neg_mul_norm_sq (n := n - 1) (c := ℓ / 2) (by positivity)
      exact (h.congr (Filter.Eventually.of_forall fun w => by ring_nf)).const_mul _
    have hcap_int : IntegrableOn (fun w : E (n - 1) =>
        (1 / Real.sqrt (1 - ‖w‖ ^ 2)) *
          (Real.exp (-ℓ * (1 - liftCap hn w ⟨n - 1, by omega⟩)) * ψ (A • O (liftCap hn w))))
        (Metric.closedBall (0 : E (n - 1)) (Real.sqrt 3 / 2)) := by
      refine hdom_int.integrableOn.mono' ?_ ?_
      · have hcont_w : ContinuousOn (fun w : E (n - 1) =>
            (1 / Real.sqrt (1 - ‖w‖ ^ 2)) *
              (Real.exp (-ℓ * (1 - liftCap hn w ⟨n - 1, by omega⟩)) * ψ (A • O (liftCap hn w))))
            (Metric.closedBall (0 : E (n - 1)) (Real.sqrt 3 / 2)) := by
          refine ContinuousOn.mul ?_ (ContinuousOn.mul ?_ ?_)
          · refine ContinuousOn.div continuousOn_const
              (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2))).continuousOn
              fun w hw => ?_
            have h34 : ‖w‖ ^ 2 ≤ 3 / 4 := by
              have h1 : ‖w‖ ≤ Real.sqrt 3 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
              have h2 := sq_le_sq' (by linarith [norm_nonneg w]) h1
              have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
              linarith
            exact (Real.sqrt_pos.mpr (by linarith)).ne'
          · have h1 : Continuous (fun w : E (n - 1) => liftCap hn w ⟨n - 1, by omega⟩) :=
              (EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).continuous.comp (continuous_liftCap hn)
            exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub h1))).continuousOn
          · refine hψ.comp (Continuous.continuousOn
              (Continuous.const_smul (O.continuous.comp (continuous_liftCap hn)) A)) fun w hw => ?_
            have h34 : ‖w‖ ^ 2 ≤ 3 / 4 := by
              have h1 : ‖w‖ ≤ Real.sqrt 3 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
              have h2 := sq_le_sq' (by linarith [norm_nonneg w]) h1
              have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
              linarith
            simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, O.norm_map,
              liftCap_norm hn (by linarith)]
        exact hcont_w.aestronglyMeasurable Metric.isClosed_closedBall.measurableSet
      · filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with w hw
        have h34 : ‖w‖ ^ 2 ≤ 3 / 4 := by
          have h1 : ‖w‖ ≤ Real.sqrt 3 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
          have h2 := sq_le_sq' (by linarith [norm_nonneg w]) h1
          have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          linarith
        have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ‖w‖ ^ 2) := by
          calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
                rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            _ ≤ Real.sqrt (1 - ‖w‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
        have hinv_le : 1 / Real.sqrt (1 - ‖w‖ ^ 2) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have hexp_le : Real.exp (-ℓ * (1 - liftCap hn w ⟨n - 1, by omega⟩)) ≤ Real.exp (-ℓ * ‖w‖ ^ 2 / 2) := by
          rw [liftCap_last]
          have h1 := one_sub_sqrt_one_sub_ge_half (sq_nonneg ‖w‖) (by linarith)
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hψ_bd : |ψ (A • O (liftCap hn w))| ≤ M := by
          have hmem : A • O (liftCap hn w) ∈ Metric.sphere (0 : E n) A := by
            simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, O.norm_map,
              liftCap_norm hn (by linarith)]
          simpa [Real.norm_eq_abs] using hM _ hmem
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg (Real.exp_pos _).le]
        calc 1 / Real.sqrt (1 - ‖w‖ ^ 2) *
              (Real.exp (-ℓ * (1 - liftCap hn w ⟨n - 1, by omega⟩)) * |ψ (A • O (liftCap hn w))|)
            ≤ 2 * (Real.exp (-ℓ * ‖w‖ ^ 2 / 2) * M) := by gcongr
          _ = 2 * M * Real.exp (-ℓ * ‖w‖ ^ 2 / 2) := by ring
    calc (ℓ / (2 * Real.pi)) ^ p * |∫ w in Metric.closedBall (0 : E (n - 1)) (Real.sqrt 3 / 2),
            (1 / Real.sqrt (1 - ‖w‖ ^ 2)) *
              (Real.exp (-ℓ * (1 - liftCap hn w ⟨n - 1, by omega⟩)) * ψ (A • O (liftCap hn w)))|
        ≤ (ℓ / (2 * Real.pi)) ^ p * ∫ w in Metric.closedBall (0 : E (n - 1)) (Real.sqrt 3 / 2),
            2 * M * Real.exp (-ℓ * ‖w‖ ^ 2 / 2) := by
          gcongr
          refine le_trans abs_integral_le_integral_abs ?_
          refine setIntegral_mono_on hcap_int.abs hdom_int.integrableOn
            Metric.isClosed_closedBall.measurableSet fun w hw => ?_
          have h34 : ‖w‖ ^ 2 ≤ 3 / 4 := by
            have h1 : ‖w‖ ≤ Real.sqrt 3 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
            have h2 := sq_le_sq' (by linarith [norm_nonneg w]) h1
            have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
            linarith
          have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ‖w‖ ^ 2) := by
            calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
                  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              _ ≤ Real.sqrt (1 - ‖w‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
          have hinv_le : 1 / Real.sqrt (1 - ‖w‖ ^ 2) ≤ 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have hexp_le : Real.exp (-ℓ * (1 - liftCap hn w ⟨n - 1, by omega⟩)) ≤ Real.exp (-ℓ * ‖w‖ ^ 2 / 2) := by
            rw [liftCap_last]
            have h1 := one_sub_sqrt_one_sub_ge_half (sq_nonneg ‖w‖) (by linarith)
            exact Real.exp_le_exp.mpr (by nlinarith)
          have hψ_bd : |ψ (A • O (liftCap hn w))| ≤ M := by
            have hmem : A • O (liftCap hn w) ∈ Metric.sphere (0 : E n) A := by
              simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, O.norm_map,
                liftCap_norm hn (by linarith)]
            simpa [Real.norm_eq_abs] using hM _ hmem
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (Real.exp_pos _).le]
          calc 1 / Real.sqrt (1 - ‖w‖ ^ 2) *
                (Real.exp (-ℓ * (1 - liftCap hn w ⟨n - 1, by omega⟩)) * |ψ (A • O (liftCap hn w))|)
              ≤ 2 * (Real.exp (-ℓ * ‖w‖ ^ 2 / 2) * M) := by gcongr
            _ = 2 * M * Real.exp (-ℓ * ‖w‖ ^ 2 / 2) := by ring
      _ ≤ (ℓ / (2 * Real.pi)) ^ p * ∫ w : E (n - 1), 2 * M * Real.exp (-ℓ * ‖w‖ ^ 2 / 2) := by
          exact mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hdom_int (Filter.Eventually.of_forall fun _ => by positivity))
            (by positivity)
      _ = 2 * M := by
          rw [integral_const_mul, ← mul_assoc, mul_comm ((ℓ / (2 * Real.pi)) ^ p), mul_assoc,
              ← integral_const_mul]
          have hnorm_g := integral_gaussian_normalized (n - 1) hℓpos 0
          simp only [sub_zero] at hnorm_g
          rw [hnorm_g, mul_one]
  -- Combine all three pieces
  have hψv : |ψ (A • v.1)| ≤ M := by
    have hmem : A • v.1 ∈ Metric.sphere (0 : E n) A := by
      simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, hv_norm]
    simpa [Real.norm_eq_abs] using hM _ hmem
  set I_cap := ∫ u in upperCap hn,
    Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
    ∂(volume : Measure (E n)).toSphere
  set I_compl := ∫ u in (upperCap hn)ᶜ,
    Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
    ∂(volume : Measure (E n)).toSphere
  unfold sphereLaplaceEta
  rw [hrot, hsplit, mul_add]
  change |(ℓ / (2 * Real.pi)) ^ p * I_cap + (ℓ / (2 * Real.pi)) ^ p * I_compl - ψ (A • v.1)| ≤ _
  calc |(ℓ / (2 * Real.pi)) ^ p * I_cap + (ℓ / (2 * Real.pi)) ^ p * I_compl - ψ (A • v.1)|
      ≤ |(ℓ / (2 * Real.pi)) ^ p * I_cap| + |(ℓ / (2 * Real.pi)) ^ p * I_compl| + |ψ (A • v.1)| := by
        have h1 := abs_sub ((ℓ / (2 * Real.pi)) ^ p * I_cap + (ℓ / (2 * Real.pi)) ^ p * I_compl) (ψ (A • v.1))
        have h2 := abs_add_le ((ℓ / (2 * Real.pi)) ^ p * I_cap) ((ℓ / (2 * Real.pi)) ^ p * I_compl)
        linarith
    _ = (ℓ / (2 * Real.pi)) ^ p * |I_cap| + (ℓ / (2 * Real.pi)) ^ p * |I_compl| + |ψ (A • v.1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ 2 * M + (ℓ / (2 * Real.pi)) ^ p * (M * ValidSet.sphereArea n * Real.exp (-ℓ / 2)) + M := by
        gcongr
    _ ≤ M * ValidSet.sphereArea n * max C₁ 1 + 2 * M + M := by
        have htail_le : (ℓ / (2 * Real.pi)) ^ p * (M * ValidSet.sphereArea n * Real.exp (-ℓ / 2)) ≤
            M * ValidSet.sphereArea n * max C₁ 1 := by
          calc (ℓ / (2 * Real.pi)) ^ p * (M * ValidSet.sphereArea n * Real.exp (-ℓ / 2))
              = M * ValidSet.sphereArea n * ((ℓ / (2 * Real.pi)) ^ p * Real.exp (-ℓ / 2)) := by ring
            _ ≤ M * ValidSet.sphereArea n * max C₁ 1 := by
                gcongr
                · exact mul_nonneg hM_nn (ValidSet.sphereArea_pos hn).le
                · exact hC_tail ℓ hℓ
        linarith

lemma abs_sphereLaplaceEta_le_eps {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 < A)
    {ψ : E n → ℝ} (hψ : ContinuousOn ψ (Metric.sphere 0 A))
    {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ ≤ ℓ) (v : Metric.sphere (0 : E n) 1) :
    |sphereLaplaceEta n A ψ ℓ v.1| ≤ sphereLaplaceEps n A ψ ℓ₀ := by
  rcases sphereLaplaceEta_uniform_bound hn hA hψ hℓ₀ with ⟨B, hB⟩
  refine le_csSup ⟨B, ?_⟩ ⟨ℓ, hℓ, v, rfl⟩
  rintro _ ⟨ℓ', hℓ', v', rfl⟩
  exact hB ℓ' hℓ' v'

lemma sphereLaplaceEps_nonneg {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 < A)
    {ψ : E n → ℝ} (hψ : ContinuousOn ψ (Metric.sphere 0 A))
    {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) :
    0 ≤ sphereLaplaceEps n A ψ ℓ₀ := by
  let v₀ : Metric.sphere (0 : E n) 1 :=
    ⟨eLast hn, by simp [Metric.mem_sphere, dist_zero_right, norm_eLast hn]⟩
  exact le_trans (abs_nonneg _) (abs_sphereLaplaceEta_le_eps hn hA hψ hℓ₀ le_rfl v₀)

lemma sphereLaplaceEps_antitone {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 < A)
    {ψ : E n → ℝ} (hψ : ContinuousOn ψ (Metric.sphere 0 A))
    {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hle : ℓ₁ ≤ ℓ₂) :
    sphereLaplaceEps n A ψ ℓ₂ ≤ sphereLaplaceEps n A ψ ℓ₁ := by
  rcases sphereLaplaceEta_uniform_bound hn hA hψ hℓ₁ with ⟨B, hB⟩
  let v₀ : Metric.sphere (0 : E n) 1 :=
    ⟨eLast hn, by simp [Metric.mem_sphere, dist_zero_right, norm_eLast hn]⟩
  refine csSup_le_csSup ⟨B, ?_⟩ ⟨|sphereLaplaceEta n A ψ ℓ₂ v₀.1|, ℓ₂, le_rfl, v₀, rfl⟩ ?_
  · rintro _ ⟨ℓ', hℓ', v', rfl⟩; exact hB ℓ' hℓ' v'
  · rintro _ ⟨ℓ', hℓ', v', rfl⟩; exact ⟨ℓ', le_trans hle hℓ', v', rfl⟩

set_option maxHeartbeats 800000 in
/-- **Lemma 3, Step A (Uniform spherical Laplace asymptotic \eqref{eq:angular}):**
For every `ψ` continuous on `∂B_A`, `ε_ψ(ℓ₀) → 0` as `ℓ₀ → ∞`. -/
theorem tendsto_sphereLaplaceEps_zero {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (hA : 0 < A)
    {ψ : E n → ℝ} (hψ : ContinuousOn ψ (Metric.sphere 0 A)) :
    Tendsto (sphereLaplaceEps n A ψ) atTop (nhds 0) := by
  set p : ℝ := ((n - 1 : ℕ) : ℝ) / 2
  have hcomp : IsCompact (Metric.sphere (0 : E n) A) := isCompact_sphere 0 A
  have hne : (Metric.sphere (0 : E n) A).Nonempty :=
    ⟨A • eLast hn, by simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, norm_eLast hn]⟩
  rcases hcomp.exists_bound_of_continuousOn hψ with ⟨M, hM⟩
  have hM_nn : 0 ≤ M := by
    rcases hne with ⟨x, hx⟩; exact le_trans (norm_nonneg (ψ x)) (hM x hx)
  have huc : UniformContinuousOn ψ (Metric.sphere 0 A) :=
    hcomp.uniformContinuousOn_of_continuous hψ
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Choose `R > 0` large enough that the Gaussian tail outside `‖ξ‖ ≤ R` is `< ε / (8 * (3 * M + 1))`
  have htail_g : Tendsto (fun R : ℝ =>
      ∫ ξ in {ξ : E (n - 1) | R < ‖ξ‖},
        (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2)) atTop (nhds 0) := by
    have hdom : Integrable (fun ξ : E (n - 1) =>
        (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2)) (volume : Measure (E (n - 1))) := by
      have h := ValidSet.integrable_exp_neg_mul_norm_sq (n := n - 1) (c := (1 / 2 : ℝ)) (by positivity)
      exact (h.congr (Filter.Eventually.of_forall fun ξ => by ring_nf)).const_mul _
    have hlim0 : Tendsto (fun R : ℝ =>
        ∫ ξ : E (n - 1), if R < ‖ξ‖ then
          (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2) else 0)
        atTop (nhds (∫ _ : E (n - 1), (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ξ : E (n - 1) => (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2)) ?_ ?_ hdom ?_
      · filter_upwards with R
        exact (Measurable.ite (isOpen_lt continuous_const continuous_norm).measurableSet
          (by fun_prop) measurable_const).aestronglyMeasurable
      · filter_upwards with R
        refine Filter.Eventually.of_forall fun ξ => ?_
        split_ifs
        · rw [Real.norm_of_nonneg (by positivity)]
        · rw [norm_zero]; positivity
      · refine Filter.Eventually.of_forall fun ξ => ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ‖ξ‖] with R hR
        exact (ite_eq_right (not_lt.mpr hR)).symm
    have heq : (fun R : ℝ => ∫ ξ in {ξ : E (n - 1) | R < ‖ξ‖},
        (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2)) =
        fun R : ℝ => ∫ ξ : E (n - 1), if R < ‖ξ‖ then
          (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2) else 0 := by
      funext R
      rw [← integral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet]
      rfl
    rw [heq]; simpa using hlim0
  rcases Metric.tendsto_atTop.mp htail_g (ε / (16 * (3 * M + 1))) (by positivity) with ⟨R₀, hR₀⟩
  set R := max R₀ 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htail_R : ∫ ξ in {ξ : E (n - 1) | R < ‖ξ‖},
      (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2) < ε / (16 * (3 * M + 1)) := by
    have h := hR₀ R (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
      (isOpen_lt continuous_const continuous_norm).measurableSet fun _ _ => by positivity)] at h
    exact h
  -- Step 2: Uniform continuity modulus `δ > 0` for `ψ` on `sphere 0 A` with tolerance `ε / 8`
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / 8) (by positivity) with ⟨δ, hδ, hδ_uc⟩
  -- Step 3: Complement decay `(ℓ / (2π))^p * e^{-ℓ/2} → 0`
  have hdecay : Tendsto (fun ℓ : ℝ => (ℓ / (2 * Real.pi)) ^ p * Real.exp (-ℓ / 2)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ p * Real.exp (-t)) atTop (nhds 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 1 zero_lt_one
    have h2 : Tendsto (fun ℓ : ℝ => (ℓ / 2) ^ p * Real.exp (-(ℓ / 2))) atTop (nhds 0) :=
      h1.comp (Tendsto.atTop_div_const zero_lt_two tendsto_id)
    have h3 : (fun ℓ : ℝ => (ℓ / (2 * Real.pi)) ^ p * Real.exp (-ℓ / 2)) =ᶠ[atTop]
        fun ℓ : ℝ => (Real.pi⁻¹) ^ p * ((ℓ / 2) ^ p * Real.exp (-(ℓ / 2))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
      rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
      congr 2; · field_simp [Real.pi_ne_zero]
      · ring
    simpa using (h2.const_mul ((Real.pi⁻¹) ^ p)).congr' h3.symm
  have hmsa_nn : 0 ≤ M * ValidSet.sphereArea n := mul_nonneg hM_nn (ValidSet.sphereArea_pos hn).le
  rcases Metric.tendsto_atTop.mp hdecay (ε / (16 * (M * ValidSet.sphereArea n + 1))) (by positivity) with ⟨L₁, hL₁⟩
  -- Step 4: Kernel convergence on `‖ξ‖ ≤ R` (independent of `v`!):
  -- `∫_{‖ξ‖ ≤ R} (2π)^{-p} |e^{-ℓ(1 - √(1 - ‖ξ‖^2/ℓ))} / √(1 - ‖ξ‖^2/ℓ) - e^{-‖ξ‖^2/2}| dξ → 0`
  have hkern_lim : Tendsto (fun ℓ : ℝ =>
      ∫ ξ in Metric.closedBall (0 : E (n - 1)) R,
        (2 * Real.pi) ^ (-p) *
          |Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) -
            Real.exp (-(‖ξ‖ ^ 2) / 2)|) atTop (nhds 0) := by
    have hdom : IntegrableOn (fun ξ : E (n - 1) =>
        (2 * Real.pi) ^ (-p) * (3 * Real.exp (-(‖ξ‖ ^ 2) / 2)))
        (Metric.closedBall (0 : E (n - 1)) R) := by
      have h := ValidSet.integrable_exp_neg_mul_norm_sq (n := n - 1) (c := (1 / 2 : ℝ)) (by positivity)
      exact ((h.congr (Filter.Eventually.of_forall fun ξ => by ring_nf)).const_mul 3).const_mul _ |>.integrableOn
    have hlim0 : Tendsto (fun ℓ : ℝ =>
        ∫ ξ in Metric.closedBall (0 : E (n - 1)) R,
          (2 * Real.pi) ^ (-p) *
            |Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) -
              Real.exp (-(‖ξ‖ ^ 2) / 2)|)
        atTop (nhds (∫ _ in Metric.closedBall (0 : E (n - 1)) R, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun ξ : E (n - 1) => (2 * Real.pi) ^ (-p) * (3 * Real.exp (-(‖ξ‖ ^ 2) / 2))) ?_ ?_ hdom ?_
      · filter_upwards [eventually_ge_atTop (4 * R ^ 2 / 3 + 1)] with ℓ hℓ
        have hℓpos : 0 < ℓ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 * R ^ 2 / 3 + 1) hℓ
        have hsqrt_c : Continuous (fun ξ : E (n - 1) => Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) :=
          Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.pow 2).div_const ℓ))
        have hexp_c : Continuous (fun ξ : E (n - 1) => Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)))) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub hsqrt_c))
        have hexp0_c : Continuous (fun ξ : E (n - 1) => Real.exp (-(‖ξ‖ ^ 2) / 2)) :=
          Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const 2)
        have hcont : ContinuousOn (fun ξ : E (n - 1) =>
            (2 * Real.pi) ^ (-p) *
              |Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) -
                Real.exp (-(‖ξ‖ ^ 2) / 2)|) (Metric.closedBall 0 R) := by
          refine ContinuousOn.mul continuousOn_const (ContinuousOn.abs (ContinuousOn.sub ?_ hexp0_c.continuousOn))
          refine ContinuousOn.div hexp_c.continuousOn hsqrt_c.continuousOn fun ξ hξ => ?_
          have hξR : ‖ξ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
          have hdiv : ‖ξ‖ ^ 2 / ℓ ≤ 3 / 4 := by
            rw [div_le_iff₀ hℓpos]
            have := sq_le_sq' (by linarith [norm_nonneg ξ]) hξR
            nlinarith
          exact (Real.sqrt_pos.mpr (by linarith)).ne'
        exact hcont.aestronglyMeasurable Metric.isClosed_closedBall.measurableSet
      · filter_upwards [eventually_ge_atTop (4 * R ^ 2 / 3 + 1)] with ℓ hℓ
        filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with ξ hξ
        have hℓpos : 0 < ℓ := by linarith [sq_nonneg R]
        have hξR : ‖ξ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
        have hdiv : ‖ξ‖ ^ 2 / ℓ ≤ 3 / 4 := by
          rw [div_le_iff₀ hℓpos]
          have := sq_le_sq' (by linarith [norm_nonneg ξ]) hξR
          nlinarith
        have hsqrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) := by
          calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
                rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            _ ≤ Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) := Real.sqrt_le_sqrt (by linarith)
        have hexp_le : Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) ≤ Real.exp (-(‖ξ‖ ^ 2) / 2) := by
          have h1 := one_sub_sqrt_one_sub_ge_half (div_nonneg (sq_nonneg _) hℓpos.le) (by linarith)
          exact Real.exp_le_exp.mpr (by
            have h2 : ℓ * (‖ξ‖ ^ 2 / ℓ / 2) ≤ ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) :=
              mul_le_mul_of_nonneg_left h1 hℓpos.le
            have h3 : ℓ * (‖ξ‖ ^ 2 / ℓ / 2) = ‖ξ‖ ^ 2 / 2 := by field_simp [hℓpos.ne']
            linarith)
        have hquot_le : Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) ≤
            2 * Real.exp (-(‖ξ‖ ^ 2) / 2) := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [Real.exp_pos (-(‖ξ‖ ^ 2) / 2)]
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr
        calc |Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) -
                Real.exp (-(‖ξ‖ ^ 2) / 2)|
            ≤ |Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)| +
              |Real.exp (-(‖ξ‖ ^ 2) / 2)| := abs_sub _ _
          _ = Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) +
              Real.exp (-(‖ξ‖ ^ 2) / 2) := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.exp_pos _).le]
          _ ≤ 3 * Real.exp (-(‖ξ‖ ^ 2) / 2) := by linarith
      · filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with ξ _
        -- Pointwise limit as `ℓ → ∞`: `ℓ * (1 - √(1 - ‖ξ‖^2/ℓ)) = ‖ξ‖^2 / (1 + √(1 - ‖ξ‖^2/ℓ)) → ‖ξ‖^2 / 2`
        have ht0 : Tendsto (fun ℓ : ℝ => ‖ξ‖ ^ 2 / ℓ) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hsqrt1 : Tendsto (fun ℓ : ℝ => Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) atTop (nhds 1) := by
          have hsub : Tendsto (fun ℓ : ℝ => 1 - ‖ξ‖ ^ 2 / ℓ) atTop (nhds 1) := by
            simpa using tendsto_const_nhds.sub ht0
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp hsub
        have hexp_lim : Tendsto (fun ℓ : ℝ => Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))))
            atTop (nhds (Real.exp (-(‖ξ‖ ^ 2) / 2))) := by
          have harg : Tendsto (fun ℓ : ℝ => -ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)))
              atTop (nhds (-(‖ξ‖ ^ 2) / 2)) := by
            have hev : (fun ℓ : ℝ => -ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) =ᶠ[atTop]
                fun ℓ : ℝ => -(‖ξ‖ ^ 2) / (1 + Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) := by
              filter_upwards [eventually_gt_atTop (‖ξ‖ ^ 2 + 1)] with ℓ hℓ
              have hℓpos : 0 < ℓ := by linarith [sq_nonneg ‖ξ‖]
              have h1t : 0 ≤ 1 - ‖ξ‖ ^ 2 / ℓ := by
                rw [sub_nonneg, div_le_one hℓpos]; linarith
              have hdenom : 0 < 1 + Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) := by
                linarith [Real.sqrt_nonneg (1 - ‖ξ‖ ^ 2 / ℓ)]
              rw [eq_div_iff hdenom.ne']
              have hsq : (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) * (1 + Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) =
                  ‖ξ‖ ^ 2 / ℓ := by
                have : (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) * (1 + Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) =
                    1 - (Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) ^ 2 := by ring
                rw [this, Real.sq_sqrt h1t]; ring
              calc -ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) * (1 + Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))
                  = -ℓ * ((1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) * (1 + Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) := by ring
                _ = -ℓ * (‖ξ‖ ^ 2 / ℓ) := by rw [hsq]
                _ = -(‖ξ‖ ^ 2) := by field_simp [hℓpos.ne']
            have hlim : Tendsto (fun ℓ : ℝ => -(‖ξ‖ ^ 2) / (1 + Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)))
                atTop (nhds (-(‖ξ‖ ^ 2) / (1 + 1))) :=
              tendsto_const_nhds.div (tendsto_const_nhds.add hsqrt1) (by norm_num)
            norm_num at hlim
            exact hlim.congr' hev.symm
          exact (Real.continuous_exp.tendsto _).comp harg
        have hquot := hexp_lim.div hsqrt1 one_ne_zero
        have hdiff := (hquot.sub (tendsto_const_nhds (x := Real.exp (-(‖ξ‖ ^ 2) / 2)))).abs.const_mul
          ((2 * Real.pi) ^ (-p))
        simpa using hdiff
    simpa using hlim0
  rcases Metric.tendsto_atTop.mp hkern_lim (ε / (16 * (M + 1))) (by positivity) with ⟨L₂, hL₂⟩
  -- Choose `L₀` large enough for all 4 conditions
  set L₀ := max (max L₁ L₂) (max (4 * R ^ 2 / 3 + 1) ((2 * A * R / δ) ^ 2 + 1))
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 * R ^ 2 / 3 + 1)
    (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨L₀, fun ℓ₀ hℓ₀ => ?_⟩
  have hℓ₀_pos : 0 < ℓ₀ := lt_of_lt_of_le hL₀_pos hℓ₀
  -- Bound `|sphereLaplaceEta n A ψ ℓ v|` by `ε / 2` for every `ℓ ≥ ℓ₀` and `v ∈ S^{n-1}`
  have hpt_bd : ∀ ℓ ≥ ℓ₀, ∀ v : Metric.sphere (0 : E n) 1,
      |sphereLaplaceEta n A ψ ℓ v.1| ≤ ε / 2 := by
    intro ℓ hℓ v
    have hℓ_L₀ : L₀ ≤ ℓ := le_trans hℓ₀ hℓ
    have hℓpos : 0 < ℓ := lt_of_lt_of_le hL₀_pos hℓ_L₀
    have hℓ_R : 4 * R ^ 2 / 3 + 1 ≤ ℓ :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ_L₀
    have hℓ_δ : (2 * A * R / δ) ^ 2 + 1 ≤ ℓ :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓ_L₀
    have hv_norm : ‖v.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using v.2
    rcases exists_linearIsometryEquiv_eLast_eq hn hv_norm with ⟨O, hOe⟩
    -- Rotate `u = O ũ` and split into `upperCap hn` and `(upperCap hn)ᶜ`
    have hrot : (∫ u : Metric.sphere (0 : E n) 1,
        Real.exp (-ℓ * (1 - inner ℝ u.1 v.1)) * ψ (A • u.1)
        ∂(volume : Measure (E n)).toSphere) =
        ∫ u : Metric.sphere (0 : E n) 1,
          Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
          ∂(volume : Measure (E n)).toSphere := by
      rw [← integral_toSphere_comp_linearIsometryEquiv O
        (fun z : E n => Real.exp (-ℓ * (1 - inner ℝ z v.1)) * ψ (A • z))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      have hinner : inner ℝ (O u.1) v.1 = u.1 ⟨n - 1, by omega⟩ := by
        simp [← hOe, O.inner_map_map, eLast, EuclideanSpace.inner_single_right]
      simp only [hinner]
    have hint_full : Integrable (fun u : Metric.sphere (0 : E n) 1 =>
        Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1))
        (volume : Measure (E n)).toSphere := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      refine Continuous.mul ?_ ?_
      · have hcoord : Continuous (fun u : Metric.sphere (0 : E n) 1 => u.1 ⟨n - 1, by omega⟩) :=
          (EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).continuous.comp continuous_subtype_val
        exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub hcoord))
      · refine hψ.comp_continuous (by fun_prop) fun u => ?_
        simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, O.norm_map,
          show ‖u.1‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using u.2]
    have hsplit := (integral_add_compl (measurableSet_upperCap hn) hint_full).symm
    -- Piece 1: complement bound `< ε / 8`
    have hpiece1 : (ℓ / (2 * Real.pi)) ^ p * |∫ u in (upperCap hn)ᶜ,
        Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
        ∂(volume : Measure (E n)).toSphere| ≤ ε / 16 := by
      have hcompl_bd : |∫ u in (upperCap hn)ᶜ,
          Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
          ∂(volume : Measure (E n)).toSphere| ≤ M * ValidSet.sphereArea n * Real.exp (-ℓ / 2) := by
        calc |∫ u in (upperCap hn)ᶜ,
                Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
                ∂(volume : Measure (E n)).toSphere|
            ≤ ∫ u in (upperCap hn)ᶜ,
                |Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)|
                ∂(volume : Measure (E n)).toSphere := abs_integral_le_integral_abs
          _ ≤ ∫ _ in (upperCap hn)ᶜ, (M * Real.exp (-ℓ / 2))
                ∂(volume : Measure (E n)).toSphere := by
              refine setIntegral_mono_on hint_full.integrableOn.abs
                (integrable_const _).integrableOn (measurableSet_upperCap hn).compl fun u hu => ?_
              have hu_lt : u.1 ⟨n - 1, by omega⟩ < 1 / 2 := not_le.mp hu
              have hexp : Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) ≤ Real.exp (-ℓ / 2) :=
                Real.exp_le_exp.mpr (by nlinarith)
              have hψ_bd : |ψ (A • O u.1)| ≤ M := by
                have hmem : A • O u.1 ∈ Metric.sphere (0 : E n) A := by
                  simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, O.norm_map,
                    show ‖u.1‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using u.2]
                simpa [Real.norm_eq_abs] using hM _ hmem
              rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, mul_comm M]
              exact mul_le_mul hexp hψ_bd (abs_nonneg _) (Real.exp_pos _).le
          _ ≤ M * ValidSet.sphereArea n * Real.exp (-ℓ / 2) := by
              rw [setIntegral_const, smul_eq_mul]
              have hmeas_le : (volume : Measure (E n)).toSphere.real (upperCap hn)ᶜ ≤ ValidSet.sphereArea n :=
                measureReal_mono (subset_univ _)
              have h1 := mul_le_mul_of_nonneg_right hmeas_le (by positivity : 0 ≤ M * Real.exp (-ℓ / 2))
              linarith
      have hdec := hL₁ ℓ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hℓ_L₀)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdec
      set I_compl_val := |∫ u in (upperCap hn)ᶜ,
        Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
        ∂(volume : Measure (E n)).toSphere|
      calc (ℓ / (2 * Real.pi)) ^ p * I_compl_val
          ≤ (ℓ / (2 * Real.pi)) ^ p * (M * ValidSet.sphereArea n * Real.exp (-ℓ / 2)) := by gcongr
        _ = (M * ValidSet.sphereArea n) * ((ℓ / (2 * Real.pi)) ^ p * Real.exp (-ℓ / 2)) := by ring
        _ ≤ (M * ValidSet.sphereArea n) * (ε / (16 * (M * ValidSet.sphereArea n + 1))) := by gcongr
        _ ≤ ε / 16 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            have hmsa : 0 ≤ M * ValidSet.sphereArea n := mul_nonneg hM_nn (ValidSet.sphereArea_pos hn).le
            nlinarith
    -- Piece 2: Cap integral rescaled by `w = ℓ^{-1/2} • ξ`
    have hg_cont : ContinuousOn (fun z : E n =>
        Real.exp (-ℓ * (1 - z ⟨n - 1, by omega⟩)) * ψ (A • O z)) (Metric.sphere 0 1) := by
      refine ContinuousOn.mul ?_ ?_
      · exact (Continuous.continuousOn (by
          have hcoord : Continuous (fun z : E n => z ⟨n - 1, by omega⟩) :=
            (EuclideanSpace.proj (⟨n - 1, by omega⟩ : Fin n)).continuous
          exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub hcoord))))
      · refine hψ.comp (by fun_prop) fun z hz => ?_
        simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, O.norm_map,
          show ‖z‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using hz]
    have hcap_rescale : (ℓ / (2 * Real.pi)) ^ p *
        (∫ u in upperCap hn, Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
          ∂(volume : Measure (E n)).toSphere) =
        ∫ ξ in Metric.closedBall (0 : E (n - 1)) (Real.sqrt (3 * ℓ) / 2),
          (2 * Real.pi) ^ (-p) *
            (Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) *
            ψ (A • O (liftCap hn ((Real.sqrt ℓ)⁻¹ • ξ))) := by
      rw [integral_toSphere_upperCap hn hg_cont]
      set s := (Real.sqrt ℓ)⁻¹
      have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hℓpos)
      -- Rescale `w = s • ξ` via `Measure.integral_comp_smul_of_nonneg`
      have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (E (n - 1))))
        (f := fun w : E (n - 1) =>
          (Metric.closedBall (0 : E (n - 1)) (Real.sqrt 3 / 2)).indicator
            (fun w => (1 / Real.sqrt (1 - ‖w‖ ^ 2)) *
              (Real.exp (-ℓ * (1 - liftCap hn w ⟨n - 1, by omega⟩)) * ψ (A • O (liftCap hn w)))) w)
        s (hR := hs_pos.le)
      rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
      have hfactor : s ^ (n - 1) = ℓ ^ (-p) := by
        rw [show s = ℓ ^ (-(1 / 2 : ℝ)) by
          rw [Real.rpow_neg hℓpos.le, ← Real.sqrt_eq_rpow],
          ← Real.rpow_natCast, ← Real.rpow_mul hℓpos.le]
        congr 1; simp [p]; ring
      have hpow_split : (ℓ / (2 * Real.pi)) ^ p = (2 * Real.pi) ^ (-p) * (s ^ (n - 1))⁻¹ := by
        rw [hfactor, ← Real.rpow_neg hℓpos.le, neg_neg, Real.div_rpow hℓpos.le (by positivity),
            Real.rpow_neg (by positivity), div_eq_mul_inv, mul_comm]
      rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
      have hinv : ∫ w : E (n - 1),
          (Metric.closedBall (0 : E (n - 1)) (Real.sqrt 3 / 2)).indicator
            (fun w => (1 / Real.sqrt (1 - ‖w‖ ^ 2)) *
              (Real.exp (-ℓ * (1 - liftCap hn w ⟨n - 1, by omega⟩)) * ψ (A • O (liftCap hn w)))) w =
          s ^ (n - 1) * ∫ ξ : E (n - 1),
            (Metric.closedBall (0 : E (n - 1)) (Real.sqrt 3 / 2)).indicator
              (fun w => (1 / Real.sqrt (1 - ‖w‖ ^ 2)) *
                (Real.exp (-ℓ * (1 - liftCap hn w ⟨n - 1, by omega⟩)) * ψ (A • O (liftCap hn w))))
              (s • ξ) := by
        rw [hsmul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hs_pos _).ne', one_mul]
      rw [hinv, hpow_split, mul_assoc, ← mul_assoc ((s ^ (n - 1))⁻¹),
          inv_mul_cancel₀ (pow_pos hs_pos _).ne', one_mul, ← integral_const_mul,
          ← integral_indicator Metric.isClosed_closedBall.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      have hmem_iff : s • ξ ∈ Metric.closedBall (0 : E (n - 1)) (Real.sqrt 3 / 2) ↔
          ξ ∈ Metric.closedBall (0 : E (n - 1)) (Real.sqrt (3 * ℓ) / 2) := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le, s]
        rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr hℓpos), Real.sqrt_mul (by norm_num)]
        constructor <;> intro h <;> linarith
      dsimp only
      by_cases hξ : ξ ∈ Metric.closedBall (0 : E (n - 1)) (Real.sqrt (3 * ℓ) / 2)
      · have hξ' : s • ξ ∈ Metric.closedBall (0 : E (n - 1)) (Real.sqrt 3 / 2) := hmem_iff.mpr hξ
        rw [indicator_of_mem hξ', indicator_of_mem hξ, liftCap_last]
        have hnsq : ‖s • ξ‖ ^ 2 = ‖ξ‖ ^ 2 / ℓ := by
          rw [norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, inv_pow,
              Real.sq_sqrt hℓpos.le, inv_mul_eq_div]
        rw [hnsq]; ring
      · have hξ' : s • ξ ∉ Metric.closedBall (0 : E (n - 1)) (Real.sqrt 3 / 2) := mt hmem_iff.mp hξ
        rw [indicator_of_notMem hξ', indicator_of_notMem hξ, mul_zero]
    -- Compare with `ψ (A • v.1) = ∫ ξ : E (n - 1), (2π)^{-p} e^{-‖ξ‖^2/2} ψ(A • v.1)`
    have hψv_eq : ψ (A • v.1) =
        ∫ ξ : E (n - 1), (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2) * ψ (A • v.1) := by
      rw [integral_mul_const]
      have h1 := integral_gaussian_normalized (n - 1) zero_lt_one 0
      simp only [sub_zero, one_div, neg_mul, one_mul, Real.inv_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at h1
      have h2 : (∫ ξ : E (n - 1), (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2)) = 1 := by
        simpa [p, neg_div] using h1
      rw [h2, one_mul]
    -- Bound the difference between `hcap_rescale` and `hψv_eq` by `3 * ε / 8`
    have hR_le_cap : R ≤ Real.sqrt (3 * ℓ) / 2 := by
      have hsq : R ^ 2 ≤ (Real.sqrt (3 * ℓ) / 2) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity)]; linarith [hℓ_R]
      exact le_of_sq_le_sq hsq (by positivity)
    set F_cap : E (n - 1) → ℝ :=
      (Metric.closedBall (0 : E (n - 1)) (Real.sqrt (3 * ℓ) / 2)).indicator fun ξ =>
        (2 * Real.pi) ^ (-p) *
          (Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) *
          ψ (A • O (liftCap hn ((Real.sqrt ℓ)⁻¹ • ξ)))
    set F_lim : E (n - 1) → ℝ := fun ξ =>
      (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2) * ψ (A • v.1)
    have hdom_full : Integrable (fun ξ : E (n - 1) =>
        (2 * Real.pi) ^ (-p) * (3 * M + 1) * Real.exp (-(‖ξ‖ ^ 2) / 2))
        (volume : Measure (E (n - 1))) := by
      have h := ValidSet.integrable_exp_neg_mul_norm_sq (n := n - 1) (c := (1 / 2 : ℝ)) (by positivity)
      exact (h.congr (Filter.Eventually.of_forall fun ξ => by ring_nf)).const_mul _
    have hF_lim_int : Integrable F_lim (volume : Measure (E (n - 1))) := by
      have h := ValidSet.integrable_exp_neg_mul_norm_sq (n := n - 1) (c := (1 / 2 : ℝ)) (by positivity)
      exact ((h.congr (Filter.Eventually.of_forall fun ξ => by ring_nf)).const_mul _).mul_const _
    have hF_cap_bd : ∀ ξ : E (n - 1), |F_cap ξ| ≤
        (2 * Real.pi) ^ (-p) * (2 * M) * Real.exp (-(‖ξ‖ ^ 2) / 2) := by
      intro ξ
      by_cases hξ : ξ ∈ Metric.closedBall (0 : E (n - 1)) (Real.sqrt (3 * ℓ) / 2)
      · simp only [F_cap, indicator_of_mem hξ]
        have hξ_le : ‖ξ‖ ≤ Real.sqrt (3 * ℓ) / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
        have hdiv : ‖ξ‖ ^ 2 / ℓ ≤ 3 / 4 := by
          rw [div_le_iff₀ hℓpos]
          have h1 := sq_le_sq' (by linarith [norm_nonneg ξ]) hξ_le
          rw [div_pow, Real.sq_sqrt (by positivity)] at h1
          linarith
        have hquot_le : Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) ≤
            2 * Real.exp (-(‖ξ‖ ^ 2) / 2) :=
          exp_cap_div_sqrt_le hℓpos (sq_nonneg _) hdiv
        have hψ_bd : |ψ (A • O (liftCap hn ((Real.sqrt ℓ)⁻¹ • ξ)))| ≤ M := by
          have hnsq : ‖(Real.sqrt ℓ)⁻¹ • ξ‖ ^ 2 = ‖ξ‖ ^ 2 / ℓ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
                Real.sq_sqrt hℓpos.le, inv_mul_eq_div]
          have hmem : A • O (liftCap hn ((Real.sqrt ℓ)⁻¹ • ξ)) ∈ Metric.sphere (0 : E n) A := by
            simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, O.norm_map,
              liftCap_norm hn (by linarith)]
          simpa [Real.norm_eq_abs] using hM _ hmem
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        calc (2 * Real.pi) ^ (-p) *
              (Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) *
              |ψ (A • O (liftCap hn ((Real.sqrt ℓ)⁻¹ • ξ)))|
            ≤ (2 * Real.pi) ^ (-p) * (2 * Real.exp (-(‖ξ‖ ^ 2) / 2)) * M := by gcongr
          _ = (2 * Real.pi) ^ (-p) * (2 * M) * Real.exp (-(‖ξ‖ ^ 2) / 2) := by ring
      · simp only [F_cap, indicator_of_notMem hξ, abs_zero]; positivity
    have hF_cap_int : Integrable F_cap (volume : Measure (E (n - 1))) := by
      refine hdom_full.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
      · have hcont_c : ContinuousOn (fun ξ : E (n - 1) =>
            (2 * Real.pi) ^ (-p) *
              (Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) *
              ψ (A • O (liftCap hn ((Real.sqrt ℓ)⁻¹ • ξ))))
            (Metric.closedBall 0 (Real.sqrt (3 * ℓ) / 2)) := by
          refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
          · have hsqrt_c : Continuous (fun ξ : E (n - 1) => Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) :=
              Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.pow 2).div_const ℓ))
            have hexp_c : Continuous (fun ξ : E (n - 1) => Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)))) :=
              Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub hsqrt_c))
            refine ContinuousOn.div hexp_c.continuousOn hsqrt_c.continuousOn fun ξ hξ => ?_
            have hξ_le : ‖ξ‖ ≤ Real.sqrt (3 * ℓ) / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
            have hdiv : ‖ξ‖ ^ 2 / ℓ ≤ 3 / 4 := by
              rw [div_le_iff₀ hℓpos]
              have h1 := sq_le_sq' (by linarith [norm_nonneg ξ]) hξ_le
              rw [div_pow, Real.sq_sqrt (by positivity)] at h1; linarith
            exact (Real.sqrt_pos.mpr (by linarith)).ne'
          · refine hψ.comp (Continuous.continuousOn
              (Continuous.const_smul (O.continuous.comp ((continuous_liftCap hn).comp
                (Continuous.const_smul continuous_id (Real.sqrt ℓ)⁻¹))) A)) fun ξ hξ => ?_
            have hξ_le : ‖ξ‖ ≤ Real.sqrt (3 * ℓ) / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
            have hdiv : ‖ξ‖ ^ 2 / ℓ ≤ 3 / 4 := by
              rw [div_le_iff₀ hℓpos]
              have h1 := sq_le_sq' (by linarith [norm_nonneg ξ]) hξ_le
              rw [div_pow, Real.sq_sqrt (by positivity)] at h1; linarith
            have hnsq : ‖(Real.sqrt ℓ)⁻¹ • ξ‖ ^ 2 = ‖ξ‖ ^ 2 / ℓ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
                  Real.sq_sqrt hℓpos.le, inv_mul_eq_div]
            simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, O.norm_map,
              liftCap_norm hn (by linarith)]
        exact (aestronglyMeasurable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr
          (hcont_c.aestronglyMeasurable Metric.isClosed_closedBall.measurableSet)
      · rw [Real.norm_eq_abs]
        exact le_trans (hF_cap_bd ξ) (by
          have : 2 * M ≤ 3 * M + 1 := by linarith
          gcongr)
    have hψv_bd : |ψ (A • v.1)| ≤ M := by
      have hmem : A • v.1 ∈ Metric.sphere (0 : E n) A := by
        simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, hv_norm]
      simpa [Real.norm_eq_abs] using hM _ hmem
    have hdiff_cap : |(ℓ / (2 * Real.pi)) ^ p *
        (∫ u in upperCap hn, Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
          ∂(volume : Measure (E n)).toSphere) - ψ (A • v.1)| ≤ 3 * ε / 8 := by
      rw [hcap_rescale, hψv_eq, ← integral_indicator Metric.isClosed_closedBall.measurableSet,
          ← integral_sub hF_cap_int hF_lim_int]
      have hsplit_R := (integral_add_compl (s := Metric.closedBall (0 : E (n - 1)) R)
        Metric.isClosed_closedBall.measurableSet (hF_cap_int.sub hF_lim_int)).symm
      -- Split into `closedBall 0 R` and `(closedBall 0 R)ᶜ = {ξ | R < ‖ξ‖}`
      have hcompl_eq : (Metric.closedBall (0 : E (n - 1)) R)ᶜ = {ξ : E (n - 1) | R < ‖ξ‖} := by
        ext ξ; simp [Metric.mem_closedBall, dist_zero_right]
      -- Outside `closedBall 0 R`: bounded by `(3 * M + 1) * htail_R ≤ ε / 16`
      have hout : |∫ ξ in (Metric.closedBall (0 : E (n - 1)) R)ᶜ, (F_cap ξ - F_lim ξ)| ≤ ε / 16 := by
        calc |∫ ξ in (Metric.closedBall (0 : E (n - 1)) R)ᶜ, (F_cap ξ - F_lim ξ)|
            ≤ ∫ ξ in (Metric.closedBall (0 : E (n - 1)) R)ᶜ, |F_cap ξ - F_lim ξ| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ ξ in (Metric.closedBall (0 : E (n - 1)) R)ᶜ,
                (3 * M + 1) * ((2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2)) := by
              refine setIntegral_mono_on (hF_cap_int.sub hF_lim_int).integrableOn.abs
                (hdom_full.congr (Filter.Eventually.of_forall fun ξ => by ring)).integrableOn
                Metric.isClosed_closedBall.measurableSet.compl fun ξ _ => ?_
              have h1 := hF_cap_bd ξ
              have h2 : |F_lim ξ| ≤ (2 * Real.pi) ^ (-p) * M * Real.exp (-(‖ξ‖ ^ 2) / 2) := by
                simp only [F_lim, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-p)),
                  abs_of_nonneg (Real.exp_pos _).le]
                calc (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2) * |ψ (A • v.1)|
                    ≤ (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2) * M := by gcongr
                  _ = (2 * Real.pi) ^ (-p) * M * Real.exp (-(‖ξ‖ ^ 2) / 2) := by ring
              have h3 := abs_sub (F_cap ξ) (F_lim ξ)
              have h4 : 0 ≤ (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2) := by positivity
              nlinarith
          _ = (3 * M + 1) * ∫ ξ in {ξ : E (n - 1) | R < ‖ξ‖},
                (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2) := by
              rw [hcompl_eq, integral_const_mul]
          _ ≤ (3 * M + 1) * (ε / (16 * (3 * M + 1))) := by gcongr
          _ = ε / 16 := by field_simp [show (3 * M + 1 : ℝ) ≠ 0 by linarith]
      -- Inside `closedBall 0 R`: split into kernel error (`≤ ε / 16`) + modulus error (`≤ ε / 8`)
      have hin : |∫ ξ in Metric.closedBall (0 : E (n - 1)) R, (F_cap ξ - F_lim ξ)| ≤ 3 * ε / 16 := by
        have hgauss_int : Integrable (fun ξ : E (n - 1) =>
            (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2)) (volume : Measure (E (n - 1))) := by
          have h := ValidSet.integrable_exp_neg_mul_norm_sq (n := n - 1) (c := (1 / 2 : ℝ)) (by positivity)
          exact (h.congr (Filter.Eventually.of_forall fun ξ => by ring_nf)).const_mul _
        have hkern_int : IntegrableOn (fun ξ : E (n - 1) =>
            M * ((2 * Real.pi) ^ (-p) *
              |Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) -
                Real.exp (-(‖ξ‖ ^ 2) / 2)|)) (Metric.closedBall 0 R) := by
          refine ((hgauss_int.const_mul (3 * M)).integrableOn).mono' ?_ ?_
          · have hcont : ContinuousOn (fun ξ : E (n - 1) =>
                M * ((2 * Real.pi) ^ (-p) *
                  |Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) -
                    Real.exp (-(‖ξ‖ ^ 2) / 2)|)) (Metric.closedBall 0 R) := by
              have hsqrt_c : Continuous (fun ξ : E (n - 1) => Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)) :=
                Real.continuous_sqrt.comp (continuous_const.sub ((continuous_norm.pow 2).div_const ℓ))
              have hexp_c : Continuous (fun ξ : E (n - 1) => Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)))) :=
                Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub hsqrt_c))
              have hexp0_c : Continuous (fun ξ : E (n - 1) => Real.exp (-(‖ξ‖ ^ 2) / 2)) :=
                Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const 2)
              refine ContinuousOn.mul continuousOn_const
                (ContinuousOn.mul continuousOn_const (ContinuousOn.abs (ContinuousOn.sub ?_ hexp0_c.continuousOn)))
              refine ContinuousOn.div hexp_c.continuousOn hsqrt_c.continuousOn fun ξ hξ => ?_
              have hξR : ‖ξ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
              have hdiv : ‖ξ‖ ^ 2 / ℓ ≤ 3 / 4 := by
                rw [div_le_iff₀ hℓpos]
                have := sq_le_sq' (by linarith [norm_nonneg ξ]) hξR; nlinarith
              exact (Real.sqrt_pos.mpr (by linarith)).ne'
            exact hcont.aestronglyMeasurable Metric.isClosed_closedBall.measurableSet
          · filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with ξ hξ
            have hξR : ‖ξ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
            have hdiv : ‖ξ‖ ^ 2 / ℓ ≤ 3 / 4 := by
              rw [div_le_iff₀ hℓpos]
              have := sq_le_sq' (by linarith [norm_nonneg ξ]) hξR; nlinarith
            have hquot_le : Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) ≤
                2 * Real.exp (-(‖ξ‖ ^ 2) / 2) :=
              exp_cap_div_sqrt_le hℓpos (sq_nonneg _) hdiv
            rw [Real.norm_of_nonneg (by positivity)]
            have h3 : |Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) -
                Real.exp (-(‖ξ‖ ^ 2) / 2)| ≤ 3 * Real.exp (-(‖ξ‖ ^ 2) / 2) := by
              have h := abs_sub (Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))
                (Real.exp (-(‖ξ‖ ^ 2) / 2))
              rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)),
                  abs_of_nonneg (Real.exp_pos _).le] at h
              linarith
            calc M * ((2 * Real.pi) ^ (-p) *
                  |Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) -
                    Real.exp (-(‖ξ‖ ^ 2) / 2)|)
                ≤ M * ((2 * Real.pi) ^ (-p) * (3 * Real.exp (-(‖ξ‖ ^ 2) / 2))) := by gcongr
              _ = 3 * M * ((2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2)) := by ring
        have hpt_in : ∀ ξ ∈ Metric.closedBall (0 : E (n - 1)) R,
            |F_cap ξ - F_lim ξ| ≤
              M * ((2 * Real.pi) ^ (-p) *
                |Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) -
                  Real.exp (-(‖ξ‖ ^ 2) / 2)|) +
              (ε / 8) * ((2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2)) := by
          intro ξ hξ
          have hξR : ‖ξ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ
          have hξ_cap : ξ ∈ Metric.closedBall (0 : E (n - 1)) (Real.sqrt (3 * ℓ) / 2) := by
            simpa [Metric.mem_closedBall, dist_zero_right] using le_trans hξR hR_le_cap
          simp only [F_cap, indicator_of_mem hξ_cap, F_lim]
          set K_ell := Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ)
          set K_0 := Real.exp (-(‖ξ‖ ^ 2) / 2)
          set u_ξ := liftCap hn ((Real.sqrt ℓ)⁻¹ • ξ)
          have hw_le : ‖(Real.sqrt ℓ)⁻¹ • ξ‖ ≤ Real.sqrt 3 / 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (Real.sqrt_pos.mpr hℓpos)]
            have h1 := le_trans hξR hR_le_cap
            rw [Real.sqrt_mul (by norm_num), mul_div_right_comm] at h1
            linarith
          have hw_sq : ‖(Real.sqrt ℓ)⁻¹ • ξ‖ ^ 2 ≤ 3 / 4 := by
            have h1 := sq_le_sq' (by linarith [norm_nonneg ((Real.sqrt ℓ)⁻¹ • ξ)]) hw_le
            have h2 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
            linarith
          have hmem1 : A • O u_ξ ∈ Metric.sphere (0 : E n) A := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hA.le,
                O.norm_map, liftCap_norm hn (by linarith), mul_one]
          have hmem2 : A • v.1 ∈ Metric.sphere (0 : E n) A := by
            simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hA, hv_norm]
          have hψ1_bd : |ψ (A • O u_ξ)| ≤ M := by simpa [Real.norm_eq_abs] using hM _ hmem1
          have hdist_lt : dist (A • O u_ξ) (A • v.1) < δ := by
            rw [dist_eq_norm, ← smul_sub, ← hOe, ← map_sub, norm_smul, Real.norm_of_nonneg hA.le,
                O.norm_map]
            have h1 := norm_liftCap_sub_eLast_le hn hw_le
            have h2 : A * ‖u_ξ - eLast hn‖ ≤ 2 * A * R / Real.sqrt ℓ := by
              calc A * ‖u_ξ - eLast hn‖ ≤ A * (2 * ‖(Real.sqrt ℓ)⁻¹ • ξ‖) := by gcongr
                _ = A * (2 * ((Real.sqrt ℓ)⁻¹ * ‖ξ‖)) := by
                    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
                _ ≤ A * (2 * ((Real.sqrt ℓ)⁻¹ * R)) := by gcongr
                _ = 2 * A * R / Real.sqrt ℓ := by ring
            have h3 : 2 * A * R / Real.sqrt ℓ < δ := by
              rw [div_lt_iff₀ (Real.sqrt_pos.mpr hℓpos)]
              have hsq : (2 * A * R / δ) ^ 2 < ℓ := by linarith
              have h4 : 2 * A * R / δ < Real.sqrt ℓ := by
                rw [Real.lt_sqrt (by positivity)]; exact hsq
              rw [div_lt_iff₀ hδ] at h4
              linarith
            linarith
          have hψ_diff : |ψ (A • O u_ξ) - ψ (A • v.1)| < ε / 8 := by
            simpa [Real.dist_eq] using hδ_uc _ hmem1 _ hmem2 hdist_lt
          have hsplit_eq : (2 * Real.pi) ^ (-p) * K_ell * ψ (A • O u_ξ) -
              (2 * Real.pi) ^ (-p) * K_0 * ψ (A • v.1) =
              (2 * Real.pi) ^ (-p) * (K_ell - K_0) * ψ (A • O u_ξ) +
              (2 * Real.pi) ^ (-p) * K_0 * (ψ (A • O u_ξ) - ψ (A • v.1)) := by ring
          rw [hsplit_eq]
          calc |(2 * Real.pi) ^ (-p) * (K_ell - K_0) * ψ (A • O u_ξ) +
                (2 * Real.pi) ^ (-p) * K_0 * (ψ (A • O u_ξ) - ψ (A • v.1))|
              ≤ |(2 * Real.pi) ^ (-p) * (K_ell - K_0) * ψ (A • O u_ξ)| +
                |(2 * Real.pi) ^ (-p) * K_0 * (ψ (A • O u_ξ) - ψ (A • v.1))| := abs_add_le _ _
            _ = (2 * Real.pi) ^ (-p) * |K_ell - K_0| * |ψ (A • O u_ξ)| +
                (2 * Real.pi) ^ (-p) * K_0 * |ψ (A • O u_ξ) - ψ (A • v.1)| := by
                rw [abs_mul, abs_mul, abs_mul, abs_mul,
                    abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-p)),
                    abs_of_nonneg (Real.exp_pos _).le]
            _ ≤ (2 * Real.pi) ^ (-p) * |K_ell - K_0| * M +
                (2 * Real.pi) ^ (-p) * K_0 * (ε / 8) := by gcongr
            _ = M * ((2 * Real.pi) ^ (-p) * |K_ell - K_0|) +
                (ε / 8) * ((2 * Real.pi) ^ (-p) * K_0) := by ring
        have hkern_lt : ∫ ξ in Metric.closedBall (0 : E (n - 1)) R,
            (2 * Real.pi) ^ (-p) *
              |Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) -
                Real.exp (-(‖ξ‖ ^ 2) / 2)| < ε / (16 * (M + 1)) := by
          have h := hL₂ ℓ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hℓ_L₀)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
            Metric.isClosed_closedBall.measurableSet fun _ _ => by positivity)] at h
          exact h
        have hgauss_ball_le : ∫ ξ in Metric.closedBall (0 : E (n - 1)) R,
            (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2) ≤ 1 := by
          calc ∫ ξ in Metric.closedBall (0 : E (n - 1)) R,
                (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2)
              ≤ ∫ ξ : E (n - 1), (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2) :=
                setIntegral_le_integral hgauss_int (Filter.Eventually.of_forall fun _ => by positivity)
            _ = 1 := by
                have h1 := integral_gaussian_normalized (n - 1) zero_lt_one 0
                simp only [sub_zero, one_div, neg_mul, one_mul,
                  Real.inv_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
                  ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at h1
                simpa [p, neg_div] using h1
        calc |∫ ξ in Metric.closedBall (0 : E (n - 1)) R, (F_cap ξ - F_lim ξ)|
            ≤ ∫ ξ in Metric.closedBall (0 : E (n - 1)) R, |F_cap ξ - F_lim ξ| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ ξ in Metric.closedBall (0 : E (n - 1)) R,
                (M * ((2 * Real.pi) ^ (-p) *
                  |Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) -
                    Real.exp (-(‖ξ‖ ^ 2) / 2)|) +
                (ε / 8) * ((2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2))) :=
              setIntegral_mono_on (hF_cap_int.sub hF_lim_int).integrableOn.abs
                (hkern_int.add (hgauss_int.const_mul (ε / 8)).integrableOn)
                Metric.isClosed_closedBall.measurableSet hpt_in
          _ = M * (∫ ξ in Metric.closedBall (0 : E (n - 1)) R,
                (2 * Real.pi) ^ (-p) *
                  |Real.exp (-ℓ * (1 - Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ))) / Real.sqrt (1 - ‖ξ‖ ^ 2 / ℓ) -
                    Real.exp (-(‖ξ‖ ^ 2) / 2)|) +
              (ε / 8) * (∫ ξ in Metric.closedBall (0 : E (n - 1)) R,
                (2 * Real.pi) ^ (-p) * Real.exp (-(‖ξ‖ ^ 2) / 2)) := by
              rw [integral_add hkern_int (hgauss_int.const_mul (ε / 8)).integrableOn,
                  integral_const_mul M, integral_const_mul (ε / 8)]
          _ ≤ M * (ε / (16 * (M + 1))) + (ε / 8) * 1 := by gcongr
          _ ≤ 3 * ε / 16 := by
              have h1 : M * (ε / (16 * (M + 1))) ≤ ε / 16 := by
                rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
                nlinarith
              linarith
      simp only [Pi.sub_apply] at hsplit_R
      calc |∫ ξ : E (n - 1), (F_cap ξ - F_lim ξ)|
          = |(∫ ξ in Metric.closedBall 0 R, (F_cap ξ - F_lim ξ)) +
              (∫ ξ in (Metric.closedBall 0 R)ᶜ, (F_cap ξ - F_lim ξ))| := by rw [hsplit_R]
        _ ≤ |∫ ξ in Metric.closedBall 0 R, (F_cap ξ - F_lim ξ)| +
            |∫ ξ in (Metric.closedBall 0 R)ᶜ, (F_cap ξ - F_lim ξ)| := abs_add_le _ _
        _ ≤ 3 * ε / 16 + ε / 16 := add_le_add hin hout
        _ ≤ 3 * ε / 8 := by linarith
    -- Combine `hpiece1` and `hdiff_cap`
    set I_cap := ∫ u in upperCap hn,
      Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
      ∂(volume : Measure (E n)).toSphere
    set I_compl := ∫ u in (upperCap hn)ᶜ,
      Real.exp (-ℓ * (1 - u.1 ⟨n - 1, by omega⟩)) * ψ (A • O u.1)
      ∂(volume : Measure (E n)).toSphere
    unfold sphereLaplaceEta
    rw [hrot, hsplit, mul_add]
    change |(ℓ / (2 * Real.pi)) ^ p * I_cap + (ℓ / (2 * Real.pi)) ^ p * I_compl - ψ (A • v.1)| ≤ _
    have hrearr : (ℓ / (2 * Real.pi)) ^ p * I_cap + (ℓ / (2 * Real.pi)) ^ p * I_compl - ψ (A • v.1) =
        ((ℓ / (2 * Real.pi)) ^ p * I_cap - ψ (A • v.1)) + (ℓ / (2 * Real.pi)) ^ p * I_compl := by ring
    rw [hrearr]
    calc |((ℓ / (2 * Real.pi)) ^ p * I_cap - ψ (A • v.1)) + (ℓ / (2 * Real.pi)) ^ p * I_compl|
        ≤ |(ℓ / (2 * Real.pi)) ^ p * I_cap - ψ (A • v.1)| + |(ℓ / (2 * Real.pi)) ^ p * I_compl| :=
          abs_add_le _ _
      _ = |(ℓ / (2 * Real.pi)) ^ p * I_cap - ψ (A • v.1)| + (ℓ / (2 * Real.pi)) ^ p * |I_compl| := by
          rw [abs_mul ((ℓ / (2 * Real.pi)) ^ p) I_compl,
              abs_of_nonneg (by positivity : 0 ≤ (ℓ / (2 * Real.pi)) ^ p)]
      _ ≤ 3 * ε / 8 + ε / 16 := add_le_add hdiff_cap hpiece1
      _ ≤ ε / 2 := by linarith
  -- Conclude `dist (sphereLaplaceEps n A ψ ℓ₀) 0 < ε`
  have heps_nn := sphereLaplaceEps_nonneg hn hA hψ hℓ₀_pos
  have heps_le : sphereLaplaceEps n A ψ ℓ₀ ≤ ε / 2 := by
    let v₀ : Metric.sphere (0 : E n) 1 :=
      ⟨eLast hn, by simp [Metric.mem_sphere, dist_zero_right, norm_eLast hn]⟩
    refine csSup_le ⟨|sphereLaplaceEta n A ψ ℓ₀ v₀.1|, ℓ₀, le_rfl, v₀, rfl⟩ ?_
    rintro _ ⟨ℓ, hℓ, v, rfl⟩
    exact hpt_bd ℓ hℓ v
  rw [Real.dist_eq, sub_zero, abs_of_nonneg heps_nn]
  linarith

end InfoTheory.PaperProofs.SibsonLargeOrder
