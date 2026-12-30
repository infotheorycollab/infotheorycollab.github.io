import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Defs

/-!
# Lemma 1 (`lem:radial-conv`): Radial Nonincreasing Preservation Under Convolution

Proves that the convolution of two nonnegative measurable radially symmetric nonincreasing
functions on `ℝ^d` (with finite convolution everywhere) is radially symmetric and nonincreasing.

Proof architecture (matching `main.tex` Lemma 1):
1. `IsRadialNoninc u`: `‖x‖₂ ≤ ‖y‖₂ → u y ≤ u x` (encodes both radial symmetry and
   monotonicity simultaneously).
2. Householder reflection `LinearIsometryEquiv` mapping any `x : Fin d → ℝ` to `‖x‖₂ • e₀`,
   preserving Lebesgue measure and Euclidean norm.
3. Exact 1D symmetric-interval convolution trapezoid monotonicity.
4. Fiberwise Fubini proof that `1_{B(r₁)} * 1_{B(r₂)}` is `IsRadialNoninc` in every `d ≥ 1`.
5. Layer-cake + Tonelli lift to arbitrary nonnegative measurable `IsRadialNoninc` functions
   (handling all superlevel set cases: `∅`, centered ball up to a null sphere, or `ℝ^d`).
-/

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

/-- A function `u : (Fin d → ℝ) → ℝ` is radially symmetric and nonincreasing iff
`‖x‖₂ ≤ ‖y‖₂ → u y ≤ u x`. -/
def IsRadialNoninc {d : ℕ} (u : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin d → ℝ, euclidNorm x ≤ euclidNorm y → u y ≤ u x

lemma IsRadialNoninc.eq_of_norm_eq {d : ℕ} {u : (Fin d → ℝ) → ℝ} (hu : IsRadialNoninc u)
    {x y : Fin d → ℝ} (h : euclidNorm x = euclidNorm y) : u x = u y :=
  le_antisymm (hu y x h.ge) (hu x y h.le)

/-- Standard `Fin d → ℝ` to `EuclideanSpace ℝ (Fin d)` equivalence preserves `euclidNorm` and `volume`. -/
lemma norm_toLp_eq_euclidNorm {d : ℕ} (x : Fin d → ℝ) :
    ‖(WithLp.equiv 2 (Fin d → ℝ)).symm x‖ = euclidNorm x := by
  rw [EuclideanSpace.norm_eq]
  unfold euclidNorm euclidNormSq
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

lemma volume_sphere_zero {d : ℕ} (hd : 1 ≤ d) (r : ℝ) :
    volume { x : Fin d → ℝ | euclidNorm x = r } = 0 := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' { x : Fin d → ℝ | euclidNorm x = r } =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) r := by
    ext y
    simp only [mem_preimage, mem_setOf_eq, Metric.mem_sphere, dist_zero_right]
    have hnorm : euclidNorm ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm y) = ‖y‖ := by
      simpa using (norm_toLp_eq_euclidNorm (WithLp.equiv 2 (Fin d → ℝ) y)).symm
    rw [hnorm]
  have hmeas : MeasurableSet { x : Fin d → ℝ | euclidNorm x = r } := by
    have hc : Continuous (euclidNorm (d := d)) := by
      unfold euclidNorm euclidNormSq; fun_prop
    exact isClosed_eq hc continuous_const |>.measurableSet
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet, hpre]
  haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  exact Measure.addHaar_sphere volume (0 : EuclideanSpace ℝ (Fin d)) r

/-- Every `x : Fin d → ℝ` (`d ≥ 1`) can be mapped by a volume-preserving Euclidean isometry
to `(euclidNorm x) • e₀`. -/
lemma exists_measurePreserving_norm_to_axis {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) :
    ∃ T : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ),
      MeasurePreserving T volume volume ∧
      (∀ z : Fin d → ℝ, euclidNorm (T z) = euclidNorm z) ∧
      (∀ z w : Fin d → ℝ, T (z - w) = T z - T w) ∧
      T x = fun i : Fin d => if i = ⟨0, hd⟩ then euclidNorm x else 0 := by
  let e0 : Fin d → ℝ := fun i => if i = ⟨0, hd⟩ then 1 else 0
  let target : Fin d → ℝ := fun i => if i = ⟨0, hd⟩ then euclidNorm x else 0
  have ht_norm : euclidNorm target = euclidNorm x := by
    unfold euclidNorm euclidNormSq target
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp only [ite_true]; exact Real.sqrt_sq (euclidNorm_nonneg x)
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  let E := EuclideanSpace ℝ (Fin d)
  let eqE : E ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmpE : MeasurePreserving eqE volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let xE : E := (WithLp.equiv 2 (Fin d → ℝ)).symm x
  let tE : E := (WithLp.equiv 2 (Fin d → ℝ)).symm target
  have hnorm_eq : ‖xE‖ = ‖tE‖ := by
    rw [norm_toLp_eq_euclidNorm, norm_toLp_eq_euclidNorm, ht_norm]
  by_cases hxt : xE = tE
  · refine ⟨MeasurableEquiv.refl _, MeasurePreserving.id _, fun _ => rfl, fun _ _ => rfl, ?_⟩
    have := congrArg (WithLp.equiv 2 (Fin d → ℝ)) hxt
    simpa [xE, tE, target] using this
  · -- Householder reflection across `(xE - tE)⊥`:
    let v : E := xE - tE
    have hv : v ≠ 0 := sub_ne_zero.mpr hxt
    let c : ℝ := 2 / ‖v‖ ^ 2
    let reflFun : E →ₗ[ℝ] E := {
      toFun := fun z => z - (c * @inner ℝ E _ z v) • v
      map_add' := fun z1 z2 => by
        rw [inner_add_left, mul_add, add_smul]; abel
      map_smul' := fun r z => by
        rw [inner_smul_left]; simp [RingHom.id_apply, smul_sub, smul_smul]; ring_nf
    }
    have hrefl_norm : ∀ z : E, ‖reflFun z‖ = ‖z‖ := fun z => by
      have hsq : ‖reflFun z‖ ^ 2 = ‖z‖ ^ 2 := by
        dsimp only [reflFun, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right]
        have hv2 : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'
        dsimp only [c]; field_simp [hv2]; ring
      nlinarith [norm_nonneg (reflFun z), norm_nonneg z]
    have hrefl_invol : ∀ z : E, reflFun (reflFun z) = z := fun z => by
      dsimp only [reflFun, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      have hv2 : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'
      have hcoef : c * (@inner ℝ E _ z v - c * @inner ℝ E _ z v * ‖v‖ ^ 2) = -(c * @inner ℝ E _ z v) := by
        dsimp only [c]; field_simp [hv2]; ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hrefl_xE : reflFun xE = tE := by
      dsimp only [reflFun, LinearMap.coe_mk, AddHom.coe_mk]
      have h2inner : 2 * @inner ℝ E _ xE v = ‖v‖ ^ 2 := by
        have h1 : ‖v‖ ^ 2 = ‖xE‖ ^ 2 - 2 * @inner ℝ E _ xE tE + ‖tE‖ ^ 2 := norm_sub_sq_real xE tE
        have h2 : @inner ℝ E _ xE v = ‖xE‖ ^ 2 - @inner ℝ E _ xE tE := by
          dsimp only [v]; rw [inner_sub_right, real_inner_self_eq_norm_sq]
        have hsq : ‖xE‖ ^ 2 = ‖tE‖ ^ 2 := by rw [hnorm_eq]
        linarith [h1, h2, hsq]
      have hv2 : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'
      have hcoef : c * @inner ℝ E _ xE v = 1 := by
        dsimp only [c]; field_simp [hv2]; linarith
      rw [hcoef, one_smul]; dsimp only [v]; abel
    let iso : E ≃ₗᵢ[ℝ] E := {
      toLinearEquiv := LinearEquiv.ofInvolutive reflFun hrefl_invol
      norm_map' := hrefl_norm
    }
    let isoMeas : E ≃ᵐ E := iso.toHomeomorph.toMeasurableEquiv
    have hmp_iso : MeasurePreserving isoMeas volume volume := iso.measurePreserving
    let T : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := (eqE.symm.trans isoMeas).trans eqE
    have hmpT : MeasurePreserving T volume volume := (hmpE.comp hmp_iso).comp hmpE.symm
    refine ⟨T, hmpT, ?_, ?_, ?_⟩
    · intro z
      have h1 : eqE.symm z = (WithLp.equiv 2 (Fin d → ℝ)).symm z := rfl
      have h2 : ∀ w : E, euclidNorm (eqE w) = ‖w‖ := fun w =>
        (norm_toLp_eq_euclidNorm w.ofLp).symm
      change euclidNorm (eqE (iso (eqE.symm z))) = euclidNorm z
      rw [h2, iso.norm_map, h1, norm_toLp_eq_euclidNorm]
    · intro z w
      change eqE (iso (eqE.symm (z - w))) = eqE (iso (eqE.symm z)) - eqE (iso (eqE.symm w))
      have hsub : eqE.symm (z - w) = eqE.symm z - eqE.symm w := rfl
      rw [hsub, map_sub]; rfl
    · change eqE (iso (eqE.symm x)) = target
      have hx_eq : eqE.symm x = xE := rfl
      rw [hx_eq]
      change eqE (reflFun xE) = target
      rw [hrefl_xE]; rfl

/-- Exact 1D symmetric-interval convolution is antitone on `[0, ∞)`. -/
lemma interval_conv_noninc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {ρ1 ρ2 : ℝ}
    (hρ1 : 0 ≤ ρ1) (hρ : ρ1 ≤ ρ2) :
    (∫⁻ t : ℝ, (Icc (-a) a).indicator 1 t * (Icc (-b) b).indicator 1 (ρ2 - t)) ≤
    (∫⁻ t : ℝ, (Icc (-a) a).indicator 1 t * (Icc (-b) b).indicator 1 (ρ1 - t)) := by
  have heval : ∀ ρ : ℝ, 0 ≤ ρ →
      (∫⁻ t : ℝ, (Icc (-a) a).indicator 1 t * (Icc (-b) b).indicator 1 (ρ - t)) =
        ENNReal.ofReal (max 0 (min a (ρ + b) - max (-a) (ρ - b))) := fun ρ _ => by
    have hind : (fun t : ℝ => (Icc (-a) a).indicator (1 : ℝ → ℝ≥0∞) t *
        (Icc (-b) b).indicator (1 : ℝ → ℝ≥0∞) (ρ - t)) =
        (Icc (max (-a) (ρ - b)) (min a (ρ + b))).indicator (1 : ℝ → ℝ≥0∞) := by
      funext t
      by_cases ht : t ∈ Icc (max (-a) (ρ - b)) (min a (ρ + b))
      · have h1 : t ∈ Icc (-a) a := ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
        have h2 : ρ - t ∈ Icc (-b) b :=
          ⟨by linarith [ht.2.trans (min_le_right _ _)], by linarith [(le_max_right _ _).trans ht.1]⟩
        simp [Set.indicator_of_mem ht, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · rw [Set.indicator_of_notMem ht]
        by_cases h1 : t ∈ Icc (-a) a
        · have h2 : ρ - t ∉ Icc (-b) b := by
            intro h2
            exact ht ⟨max_le h1.1 (by linarith [h2.2]), le_min h1.2 (by linarith [h2.1])⟩
          simp [Set.indicator_of_notMem h2]
        · simp [Set.indicator_of_notMem h1]
    rw [hind, lintegral_indicator measurableSet_Icc]
    simp only [Pi.one_apply, setLIntegral_one, Real.volume_Icc]
    rcases le_total (max (-a) (ρ - b)) (min a (ρ + b)) with hle | hle
    · rw [max_eq_right (sub_nonneg.mpr hle)]
    · rw [max_eq_left (sub_nonpos.mpr hle), ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hle), ENNReal.ofReal_zero]
  rw [heval ρ2 (hρ1.trans hρ), heval ρ1 hρ1]
  refine ENNReal.ofReal_le_ofReal (max_le_max_left 0 ?_)
  -- `min a (ρ + b) - max (-a) (ρ - b)` is antitone in `ρ ≥ 0`:
  -- Case split on `min` and `max`!
  rcases le_total a (ρ2 + b) with h1 | h1 <;> rcases le_total (-a) (ρ2 - b) with h2 | h2
  · rw [min_eq_left h1, max_eq_right h2]
    rcases le_total a (ρ1 + b) with h3 | h3 <;> rcases le_total (-a) (ρ1 - b) with h4 | h4
    · rw [min_eq_left h3, max_eq_right h4]; linarith
    · rw [min_eq_left h3, max_eq_left h4]; linarith
    · rw [min_eq_right h3, max_eq_right h4]; linarith
    · rw [min_eq_right h3, max_eq_left h4]; linarith
  · rw [min_eq_left h1, max_eq_left h2]
    rcases le_total a (ρ1 + b) with h3 | h3 <;> rcases le_total (-a) (ρ1 - b) with h4 | h4
    · rw [min_eq_left h3, max_eq_right h4]; linarith
    · rw [min_eq_left h3, max_eq_left h4]
    · rw [min_eq_right h3, max_eq_right h4]; linarith
    · rw [min_eq_right h3, max_eq_left h4]; linarith
  · rw [min_eq_right h1, max_eq_right h2]
    rcases le_total a (ρ1 + b) with h3 | h3 <;> rcases le_total (-a) (ρ1 - b) with h4 | h4
    · rw [min_eq_left h3, max_eq_right h4]; linarith
    · rw [min_eq_left h3, max_eq_left h4]; linarith
    · rw [min_eq_right h3, max_eq_right h4]; linarith
    · rw [min_eq_right h3, max_eq_left h4]; linarith
  · rw [min_eq_right h1, max_eq_left h2]
    rcases le_total a (ρ1 + b) with h3 | h3 <;> rcases le_total (-a) (ρ1 - b) with h4 | h4
    · rw [min_eq_left h3, max_eq_right h4]; linarith
    · rw [min_eq_left h3, max_eq_left h4]; linarith
    · rw [min_eq_right h3, max_eq_right h4]; linarith
    · rw [min_eq_right h3, max_eq_left h4]; linarith

/-- Convolution of two centered closed Euclidean ball indicators in `ℝ^d` (`d ≥ 1`) is
radially symmetric and nonincreasing (in `ℝ≥0∞`). -/
lemma ball_conv_lintegral_noninc {d : ℕ} (hd : 1 ≤ d) {r1 r2 : ℝ} (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    {x1 x2 : Fin d → ℝ} (hx : euclidNorm x1 ≤ euclidNorm x2) :
    (∫⁻ y : Fin d → ℝ, {z | euclidNorm z ≤ r1}.indicator 1 y *
        {z | euclidNorm z ≤ r2}.indicator 1 (x2 - y)) ≤
    (∫⁻ y : Fin d → ℝ, {z | euclidNorm z ≤ r1}.indicator 1 y *
        {z | euclidNorm z ≤ r2}.indicator 1 (x1 - y)) := by
  -- Step 1: Rotate `x1, x2` to `ρ1 • e₀` and `ρ2 • e₀`
  have hrot : ∀ x : Fin d → ℝ,
      (∫⁻ y : Fin d → ℝ, {z | euclidNorm z ≤ r1}.indicator 1 y *
          {z | euclidNorm z ≤ r2}.indicator 1 (x - y)) =
      (∫⁻ y : Fin d → ℝ, {z | euclidNorm z ≤ r1}.indicator 1 y *
          {z | euclidNorm z ≤ r2}.indicator 1 ((fun i : Fin d => if i = ⟨0, hd⟩ then euclidNorm x else 0) - y)) := fun x => by
    obtain ⟨T, hmp, hnorm, hsub, hTx⟩ := exists_measurePreserving_norm_to_axis hd x
    have hcomp := hmp.lintegral_comp_emb T.measurableEmbedding
      (fun u : Fin d → ℝ => {z | euclidNorm z ≤ r1}.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) u *
        {z | euclidNorm z ≤ r2}.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (T x - u))
    rw [hTx] at hcomp
    rw [← hcomp]
    refine lintegral_congr fun y => ?_
    have h1 : (euclidNorm (T y) ≤ r1) ↔ (euclidNorm y ≤ r1) := by rw [hnorm]
    have h2 : (euclidNorm (T x - T y) ≤ r2) ↔ (euclidNorm (x - y) ≤ r2) := by
      rw [← hsub, hnorm]
    have hi1 : {z | euclidNorm z ≤ r1}.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (T y) =
        {z | euclidNorm z ≤ r1}.indicator 1 y := by
      by_cases h : euclidNorm y ≤ r1
      · rw [Set.indicator_of_mem (h1.mpr h), Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem (fun h' => h (h1.mp h')), Set.indicator_of_notMem h]
    have hi2 : {z | euclidNorm z ≤ r2}.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (T x - T y) =
        {z | euclidNorm z ≤ r2}.indicator 1 (x - y) := by
      by_cases h : euclidNorm (x - y) ≤ r2
      · rw [Set.indicator_of_mem (h2.mpr h), Set.indicator_of_mem h]; rfl
      · rw [Set.indicator_of_notMem (fun h' => h (h2.mp h')), Set.indicator_of_notMem h]
    rw [← hTx, hi1, hi2]
  rw [hrot x2, hrot x1]
  -- Step 2: Split `Fin d` into `0` and `Fin (d - 1)` via `d = n + 1`!
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have hsplit : ∀ ρ : ℝ,
      (∫⁻ y : Fin (n + 1) → ℝ, {z | euclidNorm z ≤ r1}.indicator 1 y *
          {z | euclidNorm z ≤ r2}.indicator 1 ((fun i : Fin (n + 1) => if i = 0 then ρ else 0) - y)) =
      ∫⁻ y' : Fin n → ℝ,
        if euclidNormSq y' ≤ r1 ^ 2 ∧ euclidNormSq y' ≤ r2 ^ 2 then
          ∫⁻ t : ℝ, (Icc (-Real.sqrt (r1 ^ 2 - euclidNormSq y')) (Real.sqrt (r1 ^ 2 - euclidNormSq y'))).indicator 1 t *
            (Icc (-Real.sqrt (r2 ^ 2 - euclidNormSq y')) (Real.sqrt (r2 ^ 2 - euclidNormSq y'))).indicator 1 (ρ - t)
        else 0 := fun ρ => by
    let g : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun p =>
      {z : Fin (n + 1) → ℝ | euclidNorm z ≤ r1}.indicator 1 (e.symm p) *
      {z : Fin (n + 1) → ℝ | euclidNorm z ≤ r2}.indicator 1
        ((fun i : Fin (n + 1) => if i = 0 then ρ else 0) - e.symm p)
    have h1 := hmp.lintegral_comp_emb e.measurableEmbedding g
    have hcomp_eq : ∀ y : Fin (n + 1) → ℝ, g (e y) =
        {z | euclidNorm z ≤ r1}.indicator 1 y *
        {z | euclidNorm z ≤ r2}.indicator 1 ((fun i : Fin (n + 1) => if i = 0 then ρ else 0) - y) := fun y => by
      simp [g]
    simp_rw [hcomp_eq] at h1
    rw [h1]
    have hg_meas : AEMeasurable g (volume.prod volume) := by
      have hc : Continuous (euclidNorm (d := n + 1)) := by
        unfold euclidNorm euclidNormSq; fun_prop
      have hm1 : MeasurableSet {z : Fin (n + 1) → ℝ | euclidNorm z ≤ r1} :=
        (isClosed_le hc continuous_const).measurableSet
      have hm2 : MeasurableSet {z : Fin (n + 1) → ℝ | euclidNorm z ≤ r2} :=
        (isClosed_le hc continuous_const).measurableSet
      exact (((measurable_const.indicator hm1).comp e.symm.measurable).mul
        ((measurable_const.indicator hm2).comp (measurable_const.sub e.symm.measurable))).aemeasurable
    rw [lintegral_prod_symm _ hg_meas]
    refine lintegral_congr fun y' => ?_
    have hnorm_symm : ∀ (t : ℝ), euclidNormSq (e.symm (t, y')) = t ^ 2 + euclidNormSq y' := fun t => by
      unfold euclidNormSq
      rw [Fin.sum_univ_succ]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hnorm_sub : ∀ (t : ℝ),
        euclidNormSq ((fun i : Fin (n + 1) => if i = 0 then ρ else 0) - e.symm (t, y')) =
          (ρ - t) ^ 2 + euclidNormSq y' := fun t => by
      unfold euclidNormSq
      rw [Fin.sum_univ_succ]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Pi.sub_apply]
    by_cases hy' : euclidNormSq y' ≤ r1 ^ 2 ∧ euclidNormSq y' ≤ r2 ^ 2
    · rw [if_pos hy']
      refine lintegral_congr fun t => ?_
      dsimp only [g]
      have hcond1 : euclidNorm (e.symm (t, y')) ≤ r1 ↔
          t ∈ Icc (-Real.sqrt (r1 ^ 2 - euclidNormSq y')) (Real.sqrt (r1 ^ 2 - euclidNormSq y')) := by
        rw [← sq_le_sq₀ (euclidNorm_nonneg _) hr1, euclidNorm_sq, hnorm_symm]
        constructor
        · intro h
          have htsq : t ^ 2 ≤ (Real.sqrt (r1 ^ 2 - euclidNormSq y')) ^ 2 := by
            rw [Real.sq_sqrt (by linarith [hy'.1])]; linarith
          exact abs_le.mp (abs_le_of_sq_le_sq htsq (Real.sqrt_nonneg _))
        · intro h
          have htsq : t ^ 2 ≤ (Real.sqrt (r1 ^ 2 - euclidNormSq y')) ^ 2 := by
            have := (sq_le_sq₀ (abs_nonneg t) (Real.sqrt_nonneg _)).mpr (abs_le.mpr h)
            rwa [sq_abs] at this
          rw [Real.sq_sqrt (by linarith [hy'.1])] at htsq; linarith
      have hcond2 : euclidNorm ((fun i : Fin (n + 1) => if i = 0 then ρ else 0) - e.symm (t, y')) ≤ r2 ↔
          ρ - t ∈ Icc (-Real.sqrt (r2 ^ 2 - euclidNormSq y')) (Real.sqrt (r2 ^ 2 - euclidNormSq y')) := by
        rw [← sq_le_sq₀ (euclidNorm_nonneg _) hr2, euclidNorm_sq, hnorm_sub]
        constructor
        · intro h
          have htsq : (ρ - t) ^ 2 ≤ (Real.sqrt (r2 ^ 2 - euclidNormSq y')) ^ 2 := by
            rw [Real.sq_sqrt (by linarith [hy'.2])]; linarith
          exact abs_le.mp (abs_le_of_sq_le_sq htsq (Real.sqrt_nonneg _))
        · intro h
          have htsq : (ρ - t) ^ 2 ≤ (Real.sqrt (r2 ^ 2 - euclidNormSq y')) ^ 2 := by
            have := (sq_le_sq₀ (abs_nonneg (ρ - t)) (Real.sqrt_nonneg _)).mpr (abs_le.mpr h)
            rwa [sq_abs] at this
          rw [Real.sq_sqrt (by linarith [hy'.2])] at htsq; linarith
      have hi1 : {z | euclidNorm z ≤ r1}.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) (e.symm (t, y')) =
          (Icc (-Real.sqrt (r1 ^ 2 - euclidNormSq y')) (Real.sqrt (r1 ^ 2 - euclidNormSq y'))).indicator 1 t := by
        by_cases h : euclidNorm (e.symm (t, y')) ≤ r1
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hcond1.mp h)]; rfl
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hcond1.mpr h'))]
      have hi2 : {z | euclidNorm z ≤ r2}.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞)
            ((fun i : Fin (n + 1) => if i = 0 then ρ else 0) - e.symm (t, y')) =
          (Icc (-Real.sqrt (r2 ^ 2 - euclidNormSq y')) (Real.sqrt (r2 ^ 2 - euclidNormSq y'))).indicator 1 (ρ - t) := by
        by_cases h : euclidNorm ((fun i : Fin (n + 1) => if i = 0 then ρ else 0) - e.symm (t, y')) ≤ r2
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hcond2.mp h)]; rfl
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hcond2.mpr h'))]
      rw [hi1, hi2]
    · rw [if_neg hy']
      have hzero : ∀ t : ℝ, g (t, y') = 0 := fun t => by
        dsimp only [g]
        rw [not_and_or] at hy'
        rcases hy' with h1 | h2
        · have hnot : ¬euclidNorm (e.symm (t, y')) ≤ r1 := by
            intro hle
            have hsq := sq_le_sq₀ (euclidNorm_nonneg _) hr1 |>.mpr hle
            rw [euclidNorm_sq, hnorm_symm] at hsq
            linarith [sq_nonneg t]
          rw [Set.indicator_of_notMem hnot, zero_mul]
        · have hnot : ¬euclidNorm ((fun i : Fin (n + 1) => if i = 0 then ρ else 0) - e.symm (t, y')) ≤ r2 := by
            intro hle
            have hsq := sq_le_sq₀ (euclidNorm_nonneg _) hr2 |>.mpr hle
            rw [euclidNorm_sq, hnorm_sub] at hsq
            linarith [sq_nonneg (ρ - t)]
          rw [Set.indicator_of_notMem (show ((fun i : Fin (n + 1) => if i = 0 then ρ else 0) - e.symm (t, y')) ∉
            {z | euclidNorm z ≤ r2} from hnot), mul_zero]
      simp [hzero]
  have h0_eq : (⟨0, hd⟩ : Fin (n + 1)) = 0 := rfl
  simp_rw [h0_eq]
  rw [hsplit (euclidNorm x2), hsplit (euclidNorm x1)]
  refine lintegral_mono fun y' => ?_
  by_cases hy' : euclidNormSq y' ≤ r1 ^ 2 ∧ euclidNormSq y' ≤ r2 ^ 2
  · rw [if_pos hy', if_pos hy']
    exact interval_conv_noninc (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (euclidNorm_nonneg x1) hx
  · rw [if_neg hy', if_neg hy']

/-- Superlevel set of a radial nonincreasing function agrees a.e. with `∅`, a closed centered ball,
or `Set.univ`. -/
lemma radialNoninc_superlevel_ae {d : ℕ} (hd : 1 ≤ d) {u : (Fin d → ℝ) → ℝ}
    (hu : IsRadialNoninc u) (s : ℝ) :
    ({z : Fin d → ℝ | s < u z} =ᵐ[volume] (∅ : Set (Fin d → ℝ))) ∨
    ({z : Fin d → ℝ | s < u z} =ᵐ[volume] (Set.univ : Set (Fin d → ℝ))) ∨
    (∃ r : ℝ, 0 ≤ r ∧ {z : Fin d → ℝ | s < u z} =ᵐ[volume] {z : Fin d → ℝ | euclidNorm z ≤ r}) := by
  let S : Set ℝ := { ρ : ℝ | ∃ z : Fin d → ℝ, euclidNorm z = ρ ∧ s < u z }
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddAbove S
    · right; right
      refine ⟨sSup S, ?_, ?_⟩
      · obtain ⟨ρ, z, rfl, _⟩ := hne
        exact (euclidNorm_nonneg z).trans (le_csSup hbdd ⟨z, rfl, ‹_›⟩)
      · have hnull : volume {z : Fin d → ℝ | euclidNorm z = sSup S} = 0 := volume_sphere_zero hd (sSup S)
        have hae : ∀ᵐ z : Fin d → ℝ ∂volume, euclidNorm z ≠ sSup S := by
          rw [ae_iff]; simpa using hnull
        filter_upwards [hae] with z hz
        change (s < u z) ↔ (euclidNorm z ≤ sSup S)
        constructor
        · intro hsu; exact le_csSup hbdd ⟨z, rfl, hsu⟩
        · intro hle
          have hlt : euclidNorm z < sSup S := lt_of_le_of_ne hle hz
          obtain ⟨ρ, ⟨w, hw_norm, hwu⟩, hlt'⟩ := exists_lt_of_lt_csSup hne hlt
          exact hwu.trans_le (hu z w (by linarith [hw_norm]))
    · right; left
      filter_upwards with z
      simp only [mem_setOf_eq, mem_univ, iff_true]
      rw [not_bddAbove_iff] at hbdd
      obtain ⟨ρ, ⟨w, hw_norm, hwu⟩, hgt⟩ := hbdd (euclidNorm z)
      exact hwu.trans_le (hu z w (by linarith [hw_norm]))
  · left
    filter_upwards with z
    simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
    intro hsu; exact hne ⟨euclidNorm z, z, rfl, hsu⟩

/-- **Lemma 1 (`lem:radial-conv`):** If `u, v : ℝ^d → [0, ∞)` are measurable, radially symmetric
and nonincreasing, and `u * v` is finite (integrable) everywhere, then `u * v` is radially
symmetric and nonincreasing. -/
theorem lem_radial_conv {d : ℕ} (hd : 1 ≤ d) {u v : (Fin d → ℝ) → ℝ}
    (hu_nn : ∀ x, 0 ≤ u x) (hv_nn : ∀ x, 0 ≤ v x)
    (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu_rad : IsRadialNoninc u) (hv_rad : IsRadialNoninc v)
    (hconv_int : ∀ x : Fin d → ℝ, Integrable (fun y => u y * v (x - y)) volume) :
    IsRadialNoninc (fun x => ∫ y : Fin d → ℝ, u y * v (x - y)) := by
  intro x1 x2 hx
  have htoReal : ∀ x : Fin d → ℝ,
      ENNReal.ofReal (∫ y : Fin d → ℝ, u y * v (x - y)) =
        ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (u y) * ENNReal.ofReal (v (x - y)) := fun x => by
    rw [ofReal_integral_eq_lintegral_ofReal (hconv_int x)
      (Eventually.of_forall fun y => mul_nonneg (hu_nn y) (hv_nn (x - y)))]
    refine lintegral_congr fun y => ENNReal.ofReal_mul (hu_nn y)
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun y => mul_nonneg (hu_nn y) (hv_nn (x1 - y))),
    htoReal x2, htoReal x1]
  -- Layer-cake identity: `ENNReal.ofReal c = ∫⁻ s in Ioi (0 : ℝ), (Ioi s).indicator 1 c` for `c ≥ 0`
  have hlc : ∀ c : ℝ, 0 ≤ c →
      ENNReal.ofReal c = ∫⁻ s in Ioi (0 : ℝ), if s < c then (1 : ℝ≥0∞) else 0 := fun c hc => by
    have heq : (fun s : ℝ => if s < c then (1 : ℝ≥0∞) else 0) = (Iio c).indicator 1 := by
      funext s; by_cases h : s < c <;> simp [h]
    rw [heq, setLIntegral_indicator measurableSet_Iio]
    simp only [Pi.one_apply, setLIntegral_one,
      show Iio c ∩ Ioi 0 = Ioo 0 c by ext s; simp [and_comm], Real.volume_Ioo, sub_zero]
  have hlayer : ∀ x : Fin d → ℝ,
      (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (u y) * ENNReal.ofReal (v (x - y))) =
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
          ∫⁻ y : Fin d → ℝ, {z | s < u z}.indicator 1 y * {z | t < v z}.indicator 1 (x - y) := fun x => by
    have h1 : (∫⁻ y : Fin d → ℝ, ENNReal.ofReal (u y) * ENNReal.ofReal (v (x - y))) =
        ∫⁻ y : Fin d → ℝ, ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
          {z | s < u z}.indicator 1 y * {z | t < v z}.indicator 1 (x - y) := by
      refine lintegral_congr fun y => ?_
      rw [hlc (u y) (hu_nn y), hlc (v (x - y)) (hv_nn (x - y)), ← lintegral_mul_const _ (by
        refine Measurable.ite (measurableSet_Iio) measurable_const measurable_const)]
      refine lintegral_congr fun s => ?_
      rw [← lintegral_const_mul _ (by refine Measurable.ite measurableSet_Iio measurable_const measurable_const)]
      refine lintegral_congr fun t => ?_
      by_cases hs : s < u y <;> by_cases ht : t < v (x - y) <;> simp [hs, ht]
    rw [h1]
    have hmeas_inner : Measurable fun p : (Fin d → ℝ) × ℝ =>
        ∫⁻ t in Ioi (0 : ℝ), {z | p.2 < u z}.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) p.1 *
          {z | t < v z}.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (x - p.1) := by
      have hm : Measurable fun q : ((Fin d → ℝ) × ℝ) × ℝ =>
          {z | q.1.2 < u z}.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) q.1.1 *
          {z | q.2 < v z}.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (x - q.1.1) := by
        have hm1 : Measurable fun q : ((Fin d → ℝ) × ℝ) × ℝ =>
            if q.1.2 < u q.1.1 then (1 : ℝ≥0∞) else 0 :=
          Measurable.ite (measurableSet_lt (measurable_snd.comp measurable_fst)
            (hu_meas.comp (measurable_fst.comp measurable_fst))) measurable_const measurable_const
        have hm2 : Measurable fun q : ((Fin d → ℝ) × ℝ) × ℝ =>
            if q.2 < v (x - q.1.1) then (1 : ℝ≥0∞) else 0 :=
          Measurable.ite (measurableSet_lt measurable_snd
            (hv_meas.comp (measurable_const.sub (measurable_fst.comp measurable_fst))))
            measurable_const measurable_const
        convert hm1.mul hm2 using 1
        funext q; by_cases h1' : q.1.2 < u q.1.1 <;> by_cases h2' : q.2 < v (x - q.1.1) <;> simp [h1', h2']
      exact hm.lintegral_prod_right'
    rw [lintegral_lintegral_swap hmeas_inner.aemeasurable]
    refine lintegral_congr fun s => ?_
    have hm_st : Measurable fun p : (Fin d → ℝ) × ℝ =>
        {z | s < u z}.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) p.1 *
        {z | p.2 < v z}.indicator (1 : (Fin d → ℝ) → ℝ≥0∞) (x - p.1) := by
      have hm1 : Measurable fun p : (Fin d → ℝ) × ℝ =>
          if s < u p.1 then (1 : ℝ≥0∞) else 0 :=
        Measurable.ite (measurableSet_lt measurable_const (hu_meas.comp measurable_fst))
          measurable_const measurable_const
      have hm2 : Measurable fun p : (Fin d → ℝ) × ℝ =>
          if p.2 < v (x - p.1) then (1 : ℝ≥0∞) else 0 :=
        Measurable.ite (measurableSet_lt measurable_snd (hv_meas.comp (measurable_const.sub measurable_fst)))
          measurable_const measurable_const
      convert hm1.mul hm2 using 1
      funext p; by_cases h1' : s < u p.1 <;> by_cases h2' : p.2 < v (x - p.1) <;> simp [h1', h2']
    exact lintegral_lintegral_swap hm_st.aemeasurable
  rw [hlayer x2, hlayer x1]
  refine lintegral_mono fun s => lintegral_mono fun t => ?_
  -- Replace `{s < u}` and `{t < v}` by their a.e.-equal canonical sets (`∅`, `univ`, or `B(r)`):
  have hcongr : ∀ {A A' B B' : Set (Fin d → ℝ)} (x : Fin d → ℝ),
      A =ᵐ[volume] A' → B =ᵐ[volume] B' →
      (∫⁻ y : Fin d → ℝ, A.indicator 1 y * B.indicator 1 (x - y)) =
        ∫⁻ y : Fin d → ℝ, A'.indicator 1 y * B'.indicator 1 (x - y) := fun {A A' B B'} x hA hB => by
    have hBsub : ∀ᵐ y : Fin d → ℝ ∂volume, x - y ∈ B ↔ x - y ∈ B' :=
      (Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) x).quasiMeasurePreserving.ae hB
    refine lintegral_congr_ae ?_
    filter_upwards [hA, hBsub] with y hyA hyB
    have hA' : y ∈ A ↔ y ∈ A' := hyA
    have hB' : x - y ∈ B ↔ x - y ∈ B' := hyB
    by_cases ha : y ∈ A <;> by_cases hb : x - y ∈ B
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (hA'.mp ha),
        Set.indicator_of_mem hb, Set.indicator_of_mem (hB'.mp hb)]
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem (fun h => hb (hB'.mpr h)), mul_zero, mul_zero]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (fun h => ha (hA'.mpr h)), zero_mul, zero_mul]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (fun h => ha (hA'.mpr h)), zero_mul, zero_mul]
  rcases radialNoninc_superlevel_ae hd hu_rad s with hA | hA | ⟨r1, hr1, hA⟩ <;>
  rcases radialNoninc_superlevel_ae hd hv_rad t with hB | hB | ⟨r2, hr2, hB⟩
  · rw [hcongr x2 hA hB, hcongr x1 hA hB]; simp
  · rw [hcongr x2 hA hB, hcongr x1 hA hB]; simp
  · rw [hcongr x2 hA hB, hcongr x1 hA hB]; simp
  · rw [hcongr x2 hA hB, hcongr x1 hA hB]; simp
  · rw [hcongr x2 hA hB, hcongr x1 hA hB]; simp only [Set.indicator_univ, Pi.one_apply, mul_one]; exact le_rfl
  · rw [hcongr x2 hA hB, hcongr x1 hA hB]
    have hinv : ∀ x : Fin d → ℝ,
        (∫⁻ y : Fin d → ℝ, (Set.univ : Set (Fin d → ℝ)).indicator 1 y *
          {z | euclidNorm z ≤ r2}.indicator 1 (x - y)) =
        ∫⁻ z : Fin d → ℝ, {z | euclidNorm z ≤ r2}.indicator 1 z := fun x => by
      simp only [Set.indicator_univ, Pi.one_apply, one_mul]
      exact (Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) x).lintegral_comp_emb
        (MeasurableEquiv.subLeft x).measurableEmbedding _
    rw [hinv x2, hinv x1]
  · rw [hcongr x2 hA hB, hcongr x1 hA hB]; simp
  · rw [hcongr x2 hA hB, hcongr x1 hA hB]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]; exact le_rfl
  · rw [hcongr x2 hA hB, hcongr x1 hA hB]
    exact ball_conv_lintegral_noninc hd hr1 hr2 hx

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
