import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SemiBayes

/-!
# Second-difference inequality for `g` (Lemma 5)
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma lintegral_gLR {S : Matrix ι ι ℝ} (hS : S.PosDef) (θ : ι → ℝ) {F : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x, F x ∂(gN θ S) = ∫⁻ x, ENNReal.ofReal (gLR S θ x) * F x ∂(gN 0 S) := by
  rw [gN_withDensity hS θ]
  exact lintegral_withDensity_eq_lintegral_mul _ (continuous_gLR S θ).measurable.ennreal_ofReal hF

/-- Posterior-average comparison integrates to a comparison of prior averages. -/
lemma avg_mono {J : Type*} [Fintype J] {S : Matrix ι ι ℝ} (hS : S.PosDef) (θ : J → ι → ℝ)
    (w : J → ℝ≥0) {F G : J → EuclideanSpace ℝ ι → ℝ} (hF : ∀ j, Measurable (F j))
    (hG : ∀ j, Measurable (G j)) (hF0 : ∀ j x, 0 ≤ F j x) (hG0 : ∀ j x, 0 ≤ G j x)
    (h : ∀ x, ∑ j, (w j * gLR S (θ j) x) * F j x ≤ ∑ j, (w j * gLR S (θ j) x) * G j x) :
    ∑ j, (w j : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (F j x) ∂(gN (θ j) S) ≤
      ∑ j, (w j : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (G j x) ∂(gN (θ j) S) := by
  have key : ∀ F : J → EuclideanSpace ℝ ι → ℝ, (∀ j, Measurable (F j)) → (∀ j x, 0 ≤ F j x) →
      ∑ j, (w j : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (F j x) ∂(gN (θ j) S) =
        ∫⁻ x, ENNReal.ofReal (∑ j, (w j * gLR S (θ j) x) * F j x) ∂(gN 0 S) := by
    intro F hF hF0
    have hm : ∀ j, Measurable fun x => ENNReal.ofReal (gLR S (θ j) x) * ENNReal.ofReal (F j x) :=
      fun j => (continuous_gLR S (θ j)).measurable.ennreal_ofReal.mul (hF j).ennreal_ofReal
    calc _ = ∑ j, ∫⁻ x, (w j : ℝ≥0∞) * (ENNReal.ofReal (gLR S (θ j) x) * ENNReal.ofReal (F j x))
          ∂(gN 0 S) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_gLR hS (θ j) (hF j).ennreal_ofReal, lintegral_const_mul _ (hm j)]
      _ = ∫⁻ x, ∑ j, (w j : ℝ≥0∞) * (ENNReal.ofReal (gLR S (θ j) x) * ENNReal.ofReal (F j x))
          ∂(gN 0 S) := (lintegral_finsetSum _ fun j _ => (hm j).const_mul _).symm
      _ = _ := by
          refine lintegral_congr fun x => ?_
          have hg : ∀ j, 0 ≤ gLR S (θ j) x := fun j => (Real.exp_pos _).le
          rw [ENNReal.ofReal_sum_of_nonneg fun j _ =>
            mul_nonneg (mul_nonneg (w j).coe_nonneg (hg j)) (hF0 j x)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ENNReal.ofReal_mul (mul_nonneg (w j).coe_nonneg (hg j)),
            ENNReal.ofReal_mul (w j).coe_nonneg, ENNReal.ofReal_coe_nnreal, mul_assoc]
  rw [key F hF hF0, key G hG hG0]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h x)

/-- Data fixing a diagonalized perturbation direction and the available moment bounds. -/
structure PertData (A H R : Matrix ι ι ℝ) (k : ι → ℝ) (L C s : ℝ) : Prop where
  hA : A.PosDef
  hA2 : (A - (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).PosSemidef
  hR : R * Rᵀ = A⁻¹
  hu : IsUnit R.det
  hd : Rᵀ * H * R = diagonal k
  hk : ∑ j, k j ^ 2 ≤ 4 * L ^ 2
  hL : 0 < L
  hC : 0 ≤ C
  hs : 0 < s
  hsL : s ≤ 1 / (3 * L)
  m4 : ∫⁻ z, ENNReal.ofReal (((rat k s z - 1) / s) ^ 4) ∂(stdPi ι) ≤ ENNReal.ofReal (1000 * L ^ 4)
  m12 : ∫⁻ z, ENNReal.ofReal (((rat k s z - 1) / s) ^ 12) ∂(stdPi ι) ≤ ENNReal.ofReal C
  m6 : ∫⁻ z, ENNReal.ofReal ((rat k s z)⁻¹ ^ 6) ∂(stdPi ι) ≤ ENNReal.ofReal C

namespace PertData
variable {A H R : Matrix ι ι ℝ} {k : ι → ℝ} {L C s : ℝ}

lemma pos (D : PertData A H R k L C s) (j : ι) : 0 < 1 + s * k j :=
  pos_of_abs_le (abs_mul_k_le D.hL D.hk (by rw [abs_of_pos D.hs]; exact D.hsL)) j

lemma diag_le (D : PertData A H R k L C s) (i : ι) : A⁻¹ i i ≤ 2 := by
  have h := (inv_le_two D.hA D.hA2).diag_nonneg (i := i)
  simp at h; linarith

lemma curv (D : PertData A H R k L C s) (θ : ι → ℝ) (i : ι) :
    ∫⁻ x, ENNReal.ofReal (curvErr s (1 / (22 * L ^ 2)) ((rat k s (zc R θ x) - 1) / s)
      (rat k s (zc R θ x)) (θ i - x.ofLp i)) ∂(gN θ A⁻¹) ≤ ENNReal.ofReal (errLevel L C s) := by
  have hm := measurable_rat k s
  refine lintegral_curvErr D.hA.inv.posSemidef D.diag_le D.hL D.hC D.hs θ i
    (hm.comp (measurable_zc R θ)) (fun x => rat_pos D.pos _) ?_ ?_ ?_
  · refine le_trans (le_of_eq ?_) D.m4
    exact lintegral_noise D.hR D.hu θ (F := fun z => ENNReal.ofReal (((rat k s z - 1) / s) ^ 4))
      (by fun_prop)
  · refine le_trans (le_of_eq ?_) D.m12
    exact lintegral_noise D.hR D.hu θ (F := fun z => ENNReal.ofReal (((rat k s z - 1) / s) ^ 12))
      (by fun_prop)
  · refine le_trans (le_of_eq ?_) D.m6
    exact lintegral_noise D.hR D.hu θ (F := fun z => ENNReal.ofReal ((rat k s z)⁻¹ ^ 6))
      (by fun_prop)

lemma risk (D : PertData A H R k L C s) {θ : ι → ℝ} (v : Rule (EuclideanSpace ℝ ι) ι) :
    ∫⁻ x, ENNReal.ofReal (rat k s (zc R θ x) / 2 * loss θ (v.1 x)) ∂(gN θ A⁻¹) =
      2⁻¹ * mRisk (gN θ (A + s • H)⁻¹) θ v.1 := by
  have hm1 : Measurable fun x => ENNReal.ofReal (rat k s (zc R θ x)) * ENNReal.ofReal (loss θ (v.1 x)) :=
    ((measurable_rat k s).comp (measurable_zc R θ)).ennreal_ofReal.mul (v.meas_loss θ)
  unfold mRisk
  rw [lintegral_pert D.hA D.hR D.hu D.hd D.pos θ (v.meas_loss θ), ← lintegral_const_mul _ hm1]
  refine lintegral_congr fun x => ?_
  have h0 : 0 ≤ rat k s (zc R θ x) := (rat_pos D.pos _).le
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
    ENNReal.div_eq_inv_mul, mul_assoc]

end PertData

/-- Finite-prior two-sided inequality, for arbitrary rules in the two perturbed experiments. -/
theorem bayes_two_sided {A H R : Matrix ι ι ℝ} {k : ι → ℝ} {L C s : ℝ}
    (Dp : PertData A H R k L C s) (Dm : PertData A (-H) R (fun j => -k j) L C s)
    {J : Type*} [Fintype J] (θ : J → ι → ℝ) (hθ : ∀ j i, 0 ≤ θ j i) (w : J → ℝ≥0)
    (hw : ∑ j, w j = 1) (vp vm : Rule (EuclideanSpace ℝ ι) ι) :
    ENNReal.ofReal (1 - 2 * s ^ 2 * L ^ 2) * bayes (fun j => gN (θ j) A⁻¹) θ w ≤
      2⁻¹ * (∑ j, (w j : ℝ≥0∞) * mRisk (gN (θ j) (A + s • H)⁻¹) (θ j) vp.1) +
      2⁻¹ * (∑ j, (w j : ℝ≥0∞) * mRisk (gN (θ j) (A + s • -H)⁻¹) (θ j) vm.1) +
        ENNReal.ofReal (Fintype.card ι * errLevel L C s) := by
  have hs := Dp.hs
  have hL := Dp.hL
  have hS := Dp.hA.inv
  have hwR : ∑ j, (w j : ℝ) = 1 := by rw [← NNReal.coe_sum, hw]; rfl
  have hρ0 : 0 ≤ 1 - 2 * s ^ 2 * L ^ 2 := by
    have h1 : s * L ≤ 1 / 3 := by
      have := mul_le_mul_of_nonneg_right Dp.hsL hL.le
      have e : 1 / (3 * L) * L = 1 / 3 := by field_simp
      linarith
    have h2 : (s * L) ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  set ρ := 1 - 2 * s ^ 2 * L ^ 2
  have hρ1 : ρ ≤ 1 := by simp only [ρ]; nlinarith [sq_nonneg (s * L)]
  set a := 1 / (22 * L ^ 2)
  have ha : 0 < a := by positivity
  have hE0 : 0 ≤ errLevel L C s := by have := Dp.hC; unfold errLevel; positivity
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  let η : ℝ := ε / (Fintype.card ι + 1)
  have hη : 0 < η := by have : (0:ℝ) < ε := hε; positivity
  have hηc : Fintype.card ι * η ≤ ε := by
    have : (0:ℝ) < ε := hε
    simp only [η]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  let ω : J → EuclideanSpace ℝ ι → ℝ := fun j x => w j * gLR A⁻¹ (θ j) x
  have hω : ∀ j x, 0 ≤ ω j x := fun j x => mul_nonneg (w j).coe_nonneg (Real.exp_pos _).le
  have hωm : ∀ j, Measurable (ω j) := fun j =>
    ((continuous_gLR A⁻¹ (θ j)).measurable).const_mul _
  have hP : ∀ x, 0 < ∑ j, ω j x := by
    intro x
    obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
      by_contra hno; push Not at hno
      have : ∑ j, w j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hno j) zero_le'
      rw [hw] at this; exact one_ne_zero this
    exact Finset.sum_pos' (fun j _ => hω j x) ⟨j, Finset.mem_univ j,
      mul_pos (by exact_mod_cast hj) (Real.exp_pos _)⟩
  let u : Rule (EuclideanSpace ℝ ι) ι := ⟨fun x i => (∑ j, ω j x * θ j i) / (∑ j, ω j x) + η,
    measurable_pi_iff.mpr fun i => ((Finset.measurable_sum _ fun j _ =>
      (hωm j).mul_const _).div (Finset.measurable_sum _ fun j _ => hωm j)).add_const _,
    fun x i => add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hω j x) (hθ j i)) (hP x).le) hη⟩
  let rp : J → EuclideanSpace ℝ ι → ℝ := fun j x => rat k s (zc R (θ j) x)
  let rm : J → EuclideanSpace ℝ ι → ℝ := fun j x => rat (fun i => -k i) s (zc R (θ j) x)
  have hrpm : ∀ j, Measurable (rp j) := fun j => (measurable_rat _ _).comp (measurable_zc R (θ j))
  have hrmm : ∀ j, Measurable (rm j) := fun j => (measurable_rat _ _).comp (measurable_zc R (θ j))
  have hrp0 : ∀ j x, 0 < rp j x := fun j x => rat_pos Dp.pos _
  have hrm0 : ∀ j x, 0 < rm j x := fun j x => rat_pos Dm.pos _
  let cp : J → EuclideanSpace ℝ ι → ℝ := fun j x =>
    ∑ i, curvErr s a ((rp j x - 1) / s) (rp j x) (θ j i - x.ofLp i) / 2
  let cm : J → EuclideanSpace ℝ ι → ℝ := fun j x =>
    ∑ i, curvErr s a ((rm j x - 1) / s) (rm j x) (θ j i - x.ofLp i) / 2
  have hcurvm : ∀ (r : EuclideanSpace ℝ ι → ℝ), Measurable r → ∀ (t : ℝ) (i : ι),
      Measurable fun x : EuclideanSpace ℝ ι => curvErr s a ((r x - 1) / s) (r x) (t - x.ofLp i) / 2 := by
    intro r hr t i; unfold curvErr; fun_prop
  have hcp : ∀ j, Measurable (cp j) := fun j => Finset.measurable_sum _ fun i _ => hcurvm _ (hrpm j) _ i
  have hcm : ∀ j, Measurable (cm j) := fun j => Finset.measurable_sum _ fun i _ => hcurvm _ (hrmm j) _ i
  have hcp0 : ∀ j x, 0 ≤ cp j x := fun j x => Finset.sum_nonneg fun i _ =>
    div_nonneg (curvErr_nonneg ha) two_pos.le
  have hcm0 : ∀ j x, 0 ≤ cm j x := fun j x => Finset.sum_nonneg fun i _ =>
    div_nonneg (curvErr_nonneg ha) two_pos.le
  let G : J → EuclideanSpace ℝ ι → ℝ := fun j x =>
    rp j x / 2 * loss (θ j) (vp.1 x) + (rm j x / 2 * loss (θ j) (vm.1 x) +
      (cp j x + (cm j x + Fintype.card ι * η)))
  have hlp : ∀ j x, 0 ≤ rp j x / 2 * loss (θ j) (vp.1 x) := fun j x =>
    mul_nonneg (div_nonneg (hrp0 j x).le two_pos.le) (loss_nonneg (hθ j) (vp.pos x))
  have hlm : ∀ j x, 0 ≤ rm j x / 2 * loss (θ j) (vm.1 x) := fun j x =>
    mul_nonneg (div_nonneg (hrm0 j x).le two_pos.le) (loss_nonneg (hθ j) (vm.pos x))
  have hcη : 0 ≤ Fintype.card ι * η := by positivity
  have hmlp : ∀ j, Measurable fun x => rp j x / 2 * loss (θ j) (vp.1 x) := fun j =>
    ((hrpm j).div_const 2).mul ((measurable_loss (θ j)).comp vp.meas)
  have hmlm : ∀ j, Measurable fun x => rm j x / 2 * loss (θ j) (vm.1 x) := fun j =>
    ((hrmm j).div_const 2).mul ((measurable_loss (θ j)).comp vm.meas)
  have hmain := avg_mono hS θ w (F := fun j x => ρ * loss (θ j) (u.1 x)) (G := G)
    (fun j => ((measurable_loss (θ j)).comp u.meas).const_mul _)
    (fun j => (hmlp j).add ((hmlm j).add ((hcp j).add ((hcm j).add_const _))))
    (fun j x => mul_nonneg hρ0 (loss_nonneg (hθ j) (u.pos x)))
    (fun j x => by
      have := hlp j x; have := hlm j x; have := hcp0 j x; have := hcm0 j x
      simp only [G]; linarith)
    (fun x => by
      have hcoord : ∀ i, ρ * ∑ j, ω j x * phi (θ j i) (u.1 x i) ≤
          ∑ j, ω j x * (rp j x / 2 * phi (θ j i) (vp.1 x i) + rm j x / 2 * phi (θ j i) (vm.1 x i) +
            curvErr s a ((rp j x - 1) / s) (rp j x) (θ j i - x.ofLp i) / 2 +
            curvErr s a ((rm j x - 1) / s) (rm j x) (θ j i - x.ofLp i) / 2 + η) := by
        intro i
        exact pointwise_two_sided (fun j => hω j x) (hP x) (fun j => hθ j i) (fun j => hrp0 j x)
          (fun j => hrm0 j x) hρ1 (fun j => half_rat_add_ge hL Dp.hk
            (by rw [abs_of_pos hs]; exact Dp.hsL) _) (vp.pos x i) (vm.pos x i) hs ha hη
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcoord i
      calc ∑ j, (w j * gLR A⁻¹ (θ j) x) * (ρ * loss (θ j) (u.1 x))
          = ∑ i, ρ * ∑ j, ω j x * phi (θ j i) (u.1 x i) := by
            simp only [loss, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
              simp only [ω]; ring
        _ ≤ _ := hsum
        _ = _ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            simp only [G, cp, cm, loss, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            ring)
  -- left side
  have hleft : ENNReal.ofReal ρ * bayes (fun j => gN (θ j) A⁻¹) θ w ≤
      ∑ j, (w j : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (ρ * loss (θ j) (u.1 x)) ∂(gN (θ j) A⁻¹) := by
    calc _ ≤ ENNReal.ofReal ρ * ∑ j, (w j : ℝ≥0∞) * mRisk (gN (θ j) A⁻¹) (θ j) u.1 := by
          gcongr; exact bayes_le u
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have : ∫⁻ x, ENNReal.ofReal (ρ * loss (θ j) (u.1 x)) ∂(gN (θ j) A⁻¹) =
              ENNReal.ofReal ρ * mRisk (gN (θ j) A⁻¹) (θ j) u.1 := by
            unfold mRisk
            rw [← lintegral_const_mul _ (u.meas_loss _)]
            exact lintegral_congr fun x => ENNReal.ofReal_mul hρ0
          rw [this]; ring
  -- right side
  have hcurvInt : ∀ (H' : Matrix ι ι ℝ) (k' : ι → ℝ), PertData A H' R k' L C s → ∀ j,
      ∫⁻ x, ENNReal.ofReal (∑ i, curvErr s a ((rat k' s (zc R (θ j) x) - 1) / s)
        (rat k' s (zc R (θ j) x)) (θ j i - x.ofLp i) / 2) ∂(gN (θ j) A⁻¹) ≤
      ENNReal.ofReal (Fintype.card ι * errLevel L C s / 2) := by
    intro H' k' D' j
    have hrm' : Measurable fun x => rat k' s (zc R (θ j) x) :=
      (measurable_rat _ _).comp (measurable_zc R (θ j))
    have e1 : ∀ x : EuclideanSpace ℝ ι, ENNReal.ofReal (∑ i, curvErr s a ((rat k' s (zc R (θ j) x) - 1) / s)
        (rat k' s (zc R (θ j) x)) (θ j i - x.ofLp i) / 2) =
        ∑ i, 2⁻¹ * ENNReal.ofReal (curvErr s a ((rat k' s (zc R (θ j) x) - 1) / s)
        (rat k' s (zc R (θ j) x)) (θ j i - x.ofLp i)) := by
      intro x
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (curvErr_nonneg ha) two_pos.le]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]
    have hmi : ∀ i, Measurable fun x : EuclideanSpace ℝ ι =>
        ENNReal.ofReal (curvErr s a ((rat k' s (zc R (θ j) x) - 1) / s)
        (rat k' s (zc R (θ j) x)) (θ j i - x.ofLp i)) := fun i => by
      unfold curvErr; fun_prop
    simp_rw [e1]
    rw [lintegral_finsetSum _ fun i _ => (hmi i).const_mul _]
    calc _ ≤ ∑ _i : ι, 2⁻¹ * ENNReal.ofReal (errLevel L C s) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [lintegral_const_mul _ (hmi i)]
          gcongr
          exact D'.curv (θ j) i
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_div_of_pos two_pos,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
            ENNReal.div_eq_inv_mul]
          ring
  have hGint : ∀ j, ∫⁻ x, ENNReal.ofReal (G j x) ∂(gN (θ j) A⁻¹) ≤
      2⁻¹ * mRisk (gN (θ j) (A + s • H)⁻¹) (θ j) vp.1 +
        (2⁻¹ * mRisk (gN (θ j) (A + s • -H)⁻¹) (θ j) vm.1 +
          (ENNReal.ofReal (Fintype.card ι * errLevel L C s) + ENNReal.ofReal ε)) := by
    intro j
    have e : ∀ x, ENNReal.ofReal (G j x) = ENNReal.ofReal (rp j x / 2 * loss (θ j) (vp.1 x)) +
        (ENNReal.ofReal (rm j x / 2 * loss (θ j) (vm.1 x)) + (ENNReal.ofReal (cp j x) +
          (ENNReal.ofReal (cm j x) + ENNReal.ofReal (Fintype.card ι * η)))) := by
      intro x
      have h1 := hlp j x; have h2 := hlm j x; have h3 := hcp0 j x; have h4 := hcm0 j x
      rw [← ENNReal.ofReal_add h4 hcη, ← ENNReal.ofReal_add h3 (by linarith),
        ← ENNReal.ofReal_add h2 (by linarith), ← ENNReal.ofReal_add h1 (by linarith)]
    simp_rw [e]
    rw [lintegral_add_left (hmlp j).ennreal_ofReal, lintegral_add_left (hmlm j).ennreal_ofReal,
      lintegral_add_left (hcp j).ennreal_ofReal, lintegral_add_left (hcm j).ennreal_ofReal]
    refine add_le_add (le_of_eq (Dp.risk vp)) (add_le_add (le_of_eq (Dm.risk vm)) ?_)
    calc _ ≤ ENNReal.ofReal (Fintype.card ι * errLevel L C s / 2) +
          (ENNReal.ofReal (Fintype.card ι * errLevel L C s / 2) + ENNReal.ofReal ε) := by
          refine add_le_add (hcurvInt H k Dp j) (add_le_add (hcurvInt (-H) _ Dm j) ?_)
          simp only [lintegral_const, measure_univ, mul_one]
          exact ENNReal.ofReal_le_ofReal hηc
      _ = _ := by
          rw [← add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  calc _ ≤ _ := hleft
    _ ≤ _ := hmain
    _ ≤ ∑ j, (w j : ℝ≥0∞) * (2⁻¹ * mRisk (gN (θ j) (A + s • H)⁻¹) (θ j) vp.1 +
        (2⁻¹ * mRisk (gN (θ j) (A + s • -H)⁻¹) (θ j) vm.1 +
          (ENNReal.ofReal (Fintype.card ι * errLevel L C s) + ENNReal.ofReal ε))) :=
        Finset.sum_le_sum fun j _ => by gcongr; exact hGint j
    _ = _ := by
        have hw' : ∑ j, (w j : ℝ≥0∞) = 1 := by rw [← ENNReal.coe_finsetSum, hw]; rfl
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw', one_mul,
          ENNReal.ofReal_coe_nnreal, Finset.mul_sum]
        have c1 : ∀ x : J → ℝ≥0∞, ∑ j, (w j : ℝ≥0∞) * (2⁻¹ * x j) = ∑ j, 2⁻¹ * ((w j : ℝ≥0∞) * x j) :=
          fun x => Finset.sum_congr rfl fun j _ => by ring
        rw [c1, c1]; ring

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
