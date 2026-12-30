import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import InfoTheory.Known.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# A linear score that certifies `J_W(P)`

A minimiser of a smoothed mutual information over the row hulls gives a strictly positive score
`b x y` with `∑_x P(x) b(x, y) = 1` and `∑ P V log b ≥ J_W(P) - γ` for every row selection `V`
at once.
-/

open scoped BigOperators Topology
open Classical Filter InfoTheory InfoTheory.Bridge InfoTheory.Problems.AvcDeterministicMaximalError

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {S X Y : Type*} [Fintype S] [Fintype X] [Fintype Y]

lemma isCompact_rowHull (W : AVC S X Y) (x : X) : IsCompact (rowHull W x) :=
  (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)

lemma convex_rowHull (W : AVC S X Y) (x : X) : Convex ℝ (rowHull W x) := convex_convexHull ℝ _

lemma row_mem_rowHull (W : AVC S X Y) (s : S) (x : X) : (W s).trans x ∈ rowHull W x :=
  subset_convexHull ℝ _ ⟨s, rfl⟩

lemma rowHull_prob {W : AVC S X Y} {x : X} {v : Y → ℝ} (hv : v ∈ rowHull W x) :
    (∀ y, 0 ≤ v y) ∧ ∑ y, v y = 1 := by
  have h : rowHull W x ⊆ stdSimplex ℝ Y := by
    refine convexHull_min ?_ (convex_stdSimplex ℝ Y)
    rintro _ ⟨s, rfl⟩
    exact ⟨(W s).nonneg x, (W s).sum_one x⟩
  exact h hv

/-- Mutual information in nats as a function of an arbitrary matrix. -/
noncomputable def infoNat (P : ProbDist X) (V : X → Y → ℝ) : ℝ :=
  ∑ y, Real.negMulLog (∑ x, P.pmf x * V x y) - ∑ x, P.pmf x * ∑ y, Real.negMulLog (V x y)

lemma continuous_infoNat (P : ProbDist X) : Continuous (infoNat (Y := Y) P) := by
  unfold infoNat
  refine Continuous.sub ?_ ?_
  · refine continuous_finsetSum _ fun y _ => Real.continuous_negMulLog.comp ?_
    fun_prop
  · refine continuous_finsetSum _ fun x _ => continuous_const.mul ?_
    refine continuous_finsetSum _ fun y _ => Real.continuous_negMulLog.comp ?_
    fun_prop

lemma mutualInfo_joint_mul_log (P : ProbDist X) (V : DMC X Y) :
    mutualInfo (V.joint P) * Real.log 2 = infoNat P V.trans := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hfst : ∀ x, (V.joint P).fst.pmf x = P.pmf x := by
    intro x
    change ∑ y, P.pmf x * V.trans x y = _
    rw [← Finset.mul_sum, V.sum_one, mul_one]
  have hjoint : ∑ xy : X × Y, Real.negMulLog ((V.joint P).pmf xy) =
      ∑ x, Real.negMulLog (P.pmf x) + ∑ x, P.pmf x * ∑ y, Real.negMulLog (V.trans x y) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change ∑ y, Real.negMulLog (P.pmf x * V.trans x y) = _
    simp only [Real.negMulLog_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, V.sum_one, one_mul, Finset.mul_sum]
  unfold mutualInfo
  rw [Known.shannonEntropy_eq_sum_negMulLog, Known.shannonEntropy_eq_sum_negMulLog,
    Known.shannonEntropy_eq_sum_negMulLog, hjoint]
  simp only [hfst]
  unfold infoNat
  change (_ + (∑ y, Real.negMulLog (∑ x, P.pmf x * V.trans x y)) / _ - _) * _ = _
  field_simp
  ring

lemma rowConvexInfo_le {W : AVC S X Y} (P : ProbDist X) {V : DMC X Y} (hV : IsRowSelection W V) :
    rowConvexInfo W P ≤ mutualInfo (V.joint P) :=
  csInf_le ⟨0, by rintro _ ⟨V, _, rfl⟩; exact mutualInfo_nonneg _⟩ ⟨V, hV, rfl⟩

lemma rowConvexInfo_nonneg (W : AVC S X Y) (P : ProbDist X) : 0 ≤ rowConvexInfo W P :=
  Real.sInf_nonneg (by rintro _ ⟨V, _, rfl⟩; exact mutualInfo_nonneg _)

/-- A selection from the row hulls as a channel. -/
def selChannel (W : AVC S X Y) (V : X → Y → ℝ) (hV : ∀ x, V x ∈ rowHull W x) : DMC X Y where
  trans := V
  nonneg x := (rowHull_prob (hV x)).1
  sum_one x := (rowHull_prob (hV x)).2

lemma rowConvexInfo_le_infoNat {W : AVC S X Y} (P : ProbDist X) {V : X → Y → ℝ}
    (hV : ∀ x, V x ∈ rowHull W x) : rowConvexInfo W P * Real.log 2 ≤ infoNat P V := by
  rw [show infoNat P V = infoNat P (selChannel W V hV).trans from rfl, ← mutualInfo_joint_mul_log]
  exact mul_le_mul_of_nonneg_right (rowConvexInfo_le P (V := selChannel W V hV) hV)
    (Real.log_nonneg one_le_two)

lemma infoNat_eq_score (P : ProbDist X) (U : X → Y → ℝ) :
    infoNat P U = ∑ x, ∑ y, P.pmf x * U x y *
      (Real.log (U x y) - Real.log (∑ x', P.pmf x' * U x' y)) := by
  have h1 : ∑ y, Real.negMulLog (∑ x, P.pmf x * U x y) =
      ∑ x, ∑ y, -(P.pmf x * U x y * Real.log (∑ x', P.pmf x' * U x' y)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Real.negMulLog, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  unfold infoNat
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by rw [Real.negMulLog]; ring

/-- Directional derivative of the mutual information at a strictly positive matrix. -/
lemma hasDerivAt_infoNat (P : ProbDist X) (U D : X → Y → ℝ) (hU : ∀ x y, 0 < U x y)
    (hQ : ∀ y, 0 < ∑ x, P.pmf x * U x y) :
    HasDerivAt (fun t : ℝ => infoNat P fun x y => U x y + t * D x y)
      (∑ x, ∑ y, P.pmf x * D x y *
        (Real.log (U x y) - Real.log (∑ x', P.pmf x' * U x' y))) 0 := by
  have hlin : ∀ x y, HasDerivAt (fun t : ℝ => U x y + t * D x y) (D x y) 0 := by
    intro x y
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (D x y)).const_add (U x y)
  have h1 : ∀ y, HasDerivAt (fun t : ℝ => Real.negMulLog (∑ x, P.pmf x * (U x y + t * D x y)))
      ((-Real.log (∑ x, P.pmf x * U x y) - 1) * ∑ x, P.pmf x * D x y) 0 := by
    intro y
    have hs : HasDerivAt (fun t : ℝ => ∑ x, P.pmf x * (U x y + t * D x y))
        (∑ x, P.pmf x * D x y) 0 := HasDerivAt.fun_sum fun x _ => (hlin x y).const_mul _
    have hn := Real.hasDerivAt_negMulLog (hQ y).ne'
    exact HasDerivAt.comp (h₂ := Real.negMulLog) (0 : ℝ) (by simpa using hn) hs
  have h2 : ∀ x y, HasDerivAt (fun t : ℝ => Real.negMulLog (U x y + t * D x y))
      ((-Real.log (U x y) - 1) * D x y) 0 := by
    intro x y
    have hn := Real.hasDerivAt_negMulLog (hU x y).ne'
    exact HasDerivAt.comp (h₂ := Real.negMulLog) (0 : ℝ) (by simpa using hn) (hlin x y)
  have h3 := (HasDerivAt.fun_sum (u := Finset.univ) fun y _ => h1 y).sub
    (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
      (HasDerivAt.fun_sum (u := Finset.univ) fun y _ => h2 x y).const_mul (P.pmf x))
  refine h3.congr_deriv ?_
  have h4 : ∑ y, (-Real.log (∑ x, P.pmf x * U x y) - 1) * ∑ x, P.pmf x * D x y =
      ∑ x, ∑ y, (-Real.log (∑ x', P.pmf x' * U x' y) - 1) * (P.pmf x * D x y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
  rw [h4, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- One shift works for `negMulLog` on all of `[0, 1]`. -/
lemma exists_shift {κ : ℝ} (hκ : 0 < κ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ κ ∧
    ∀ v ∈ Set.Icc (0 : ℝ) 1, |Real.negMulLog (v + ε) - Real.negMulLog v| ≤ κ := by
  have huc : UniformContinuousOn Real.negMulLog (Set.Icc (0 : ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuousOn_iff.mp huc κ hκ
  refine ⟨min (d / 2) (min 1 κ), by positivity, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), fun v hv => ?_⟩
  set ε := min (d / 2) (min 1 κ) with hε
  have h0 : 0 < ε := by positivity
  have h1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : ε ≤ d / 2 := min_le_left _ _
  have := h (v + ε) ⟨by linarith [hv.1], by linarith [hv.2]⟩ v ⟨hv.1, by linarith [hv.2]⟩
    (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos h0]; linarith)
  rw [Real.dist_eq] at this
  exact this.le

/-- The dual certificate. -/
theorem exists_score [Nonempty S] (W : AVC S X Y) (P : ProbDist X) {γ : ℝ} (hγ : 0 < γ) :
    ∃ b : X → Y → ℝ, (∀ x y, 0 < b x y) ∧ (∀ y, ∑ x, P.pmf x * b x y = 1) ∧
      ∀ V : X → Y → ℝ, (∀ x, V x ∈ rowHull W x) →
        (rowConvexInfo W P - γ) * Real.log 2 ≤ ∑ x, ∑ y, P.pmf x * V x y * Real.log (b x y) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  set c : ℝ := (Fintype.card Y : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  obtain ⟨ε, hε0, hε1, hεκ, hshift⟩ := exists_shift (κ := γ * Real.log 2 / (4 * c + 1)) (by positivity)
  set κ := γ * Real.log 2 / (4 * c + 1) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκc : 4 * c * κ ≤ γ * Real.log 2 := by
    rw [hκ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hγ hl]
  let K : Set (X → Y → ℝ) := Set.pi Set.univ fun x => rowHull W x
  have hKc : IsCompact K := isCompact_univ_pi fun x => isCompact_rowHull W x
  have hKconv : Convex ℝ K := convex_pi fun x _ => convex_rowHull W x
  have hKne : K.Nonempty :=
    ⟨fun x => (W (Classical.arbitrary S)).trans x, fun x _ => row_mem_rowHull W _ x⟩
  have hcont : Continuous fun V : X → Y → ℝ => infoNat P fun x y => V x y + ε :=
    (continuous_infoNat P).comp (by fun_prop)
  obtain ⟨V₀, hV₀, hmin⟩ := hKc.exists_isMinOn hKne hcont.continuousOn
  have hV₀' : ∀ x, V₀ x ∈ rowHull W x := fun x => hV₀ x trivial
  have hv0 : ∀ x y, 0 ≤ V₀ x y := fun x => (rowHull_prob (hV₀' x)).1
  have hv1 : ∀ x y, V₀ x y ≤ 1 := fun x y => by
    rw [← (rowHull_prob (hV₀' x)).2]
    exact Finset.single_le_sum (fun y _ => hv0 x y) (Finset.mem_univ y)
  set U : X → Y → ℝ := fun x y => V₀ x y + ε with hU
  have hU0 : ∀ x y, ε ≤ U x y := fun x y => by simp only [hU]; linarith [hv0 x y]
  set Q : Y → ℝ := fun y => ∑ x, P.pmf x * U x y with hQ
  have hQeq : ∀ y, Q y = ∑ x, P.pmf x * V₀ x y + ε := fun y => by
    simp only [hQ, hU, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
  have hQ0' : ∀ y, 0 ≤ ∑ x, P.pmf x * V₀ x y := fun y =>
    Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (hv0 x y)
  have hQ1' : ∀ y, ∑ x, P.pmf x * V₀ x y ≤ 1 := fun y => by
    rw [← P.sum_one]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (P.nonneg x) (hv1 x y)
  have hQ0 : ∀ y, ε ≤ Q y := fun y => by rw [hQeq]; linarith [hQ0' y]
  have hQpos : ∀ y, 0 < Q y := fun y => hε0.trans_le (hQ0 y)
  have hUpos : ∀ x y, 0 < U x y := fun x y => hε0.trans_le (hU0 x y)
  have hlogb : ∀ x y, Real.log (U x y / Q y) = Real.log (U x y) - Real.log (Q y) := fun x y =>
    Real.log_div (hUpos x y).ne' (hQpos y).ne'
  refine ⟨fun x y => U x y / Q y, fun x y => div_pos (hUpos x y) (hQpos y), fun y => ?_,
    fun V hV => ?_⟩
  · calc ∑ x, P.pmf x * (U x y / Q y) = (∑ x, P.pmf x * U x y) / Q y := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
      _ = 1 := div_self (hQpos y).ne'
  · -- first-order optimality
    have hder := hasDerivAt_infoNat P U (fun x y => V x y - V₀ x y) hUpos hQpos
    have hopt : 0 ≤ ∑ x, ∑ y, P.pmf x * (V x y - V₀ x y) *
        (Real.log (U x y) - Real.log (Q y)) := by
      refine ge_of_tendsto hder.tendsto_slope_zero_right ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hmem : (fun x y => V₀ x y + t * (V x y - V₀ x y)) ∈ K := by
        have := hKconv hV₀ (fun x _ => hV x : V ∈ K) (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le
          (by ring)
        convert this using 1
        funext x y
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have h := hmin hmem
      simp only [Set.mem_setOf_eq] at h
      have h' : infoNat P (fun x y => U x y + 0 * (V x y - V₀ x y)) ≤
          infoNat P (fun x y => U x y + (0 + t) * (V x y - V₀ x y)) := by
        convert h using 3 with x y x y
        · simp [hU]
        · funext z; simp only [hU]; ring
      exact smul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr h')
    have hsplit : ∑ x, ∑ y, P.pmf x * V x y * Real.log (U x y / Q y) =
        ∑ x, ∑ y, P.pmf x * (V x y - V₀ x y) * (Real.log (U x y) - Real.log (Q y)) +
        (infoNat P U - ∑ x, ∑ y, P.pmf x * (ε * (Real.log (U x y) - Real.log (Q y)))) := by
      rw [infoNat_eq_score, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hlogb]
      simp only [hU, hQ]; ring
    have hinfo : infoNat P V₀ - 2 * c * κ ≤ infoNat P U := by
      have h1 : ∑ y, Real.negMulLog (∑ x, P.pmf x * V₀ x y) - c * κ ≤
          ∑ y, Real.negMulLog (∑ x, P.pmf x * U x y) := by
        have : c * κ = ∑ _y : Y, κ := by simp [hc]
        rw [this, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun y _ => ?_
        have := (abs_le.mp (hshift _ ⟨hQ0' y, hQ1' y⟩)).1
        have e := hQeq y
        simp only [hQ] at e
        rw [e]; linarith
      have h2 : ∑ x, P.pmf x * ∑ y, Real.negMulLog (U x y) ≤
          ∑ x, P.pmf x * ∑ y, Real.negMulLog (V₀ x y) + c * κ := by
        have : c * κ = ∑ x, P.pmf x * ∑ _y : Y, κ := by
          rw [← Finset.sum_mul, P.sum_one, one_mul]; simp [hc]
        rw [this, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (P.nonneg x)
        have := (abs_le.mp (hshift _ ⟨hv0 x y, hv1 x y⟩)).2
        simp only [hU]; linarith
      unfold infoNat
      linarith
    have hsmall : ∑ x, ∑ y, P.pmf x * (ε * (Real.log (U x y) - Real.log (Q y))) ≤ 2 * c * κ := by
      have h1 : ∀ x y, ε * (Real.log (U x y) - Real.log (Q y)) ≤ 2 * κ := by
        intro x y
        have hu : Real.log (U x y) ≤ Real.log 2 :=
          Real.log_le_log (hUpos x y) (by simp only [hU]; linarith [hv1 x y])
        have hq : Real.log ε ≤ Real.log (Q y) := Real.log_le_log hε0 (hQ0 y)
        have h0 := (abs_le.mp (hshift 0 ⟨le_rfl, zero_le_one⟩)).2
        rw [zero_add, Real.negMulLog_zero, sub_zero, Real.negMulLog] at h0
        nlinarith [mul_le_mul_of_nonneg_left hu hε0.le, mul_le_mul_of_nonneg_left hq hε0.le,
          mul_le_mul_of_nonneg_left hl1 hε0.le]
      calc _ ≤ ∑ x, ∑ _y : Y, P.pmf x * (2 * κ) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (h1 x y) (P.nonneg x)
        _ = _ := by
            simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
            rw [← Finset.mul_sum, ← Finset.sum_mul, P.sum_one]; ring
    have hJ := rowConvexInfo_le_infoNat P hV₀'
    rw [hsplit]
    linarith

/-- Letterwise form: `h x` bounds the expected log-score at `x` from below for every state. -/
theorem exists_score_letter [Nonempty S] (W : AVC S X Y) (P : ProbDist X) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (b : X → Y → ℝ) (h : X → ℝ), (∀ x y, 0 < b x y) ∧ (∀ y, ∑ x, P.pmf x * b x y = 1) ∧
      (∀ s x, h x ≤ ∑ y, (W s).trans x y * Real.log (b x y)) ∧
      (rowConvexInfo W P - γ) * Real.log 2 ≤ ∑ x, P.pmf x * h x := by
  obtain ⟨b, hb, hb1, hV⟩ := exists_score W P hγ
  have hmin : ∀ x, ∃ s, ∀ s', ∑ y, (W s).trans x y * Real.log (b x y) ≤
      ∑ y, (W s').trans x y * Real.log (b x y) := fun x => by
    obtain ⟨s, _, hs⟩ := Finset.exists_min_image (Finset.univ : Finset S)
      (fun s => ∑ y, (W s).trans x y * Real.log (b x y)) Finset.univ_nonempty
    exact ⟨s, fun s' => hs s' (Finset.mem_univ _)⟩
  choose σ hσ using hmin
  refine ⟨b, fun x => ∑ y, (W (σ x)).trans x y * Real.log (b x y), hb, hb1, fun s x => hσ x s,
    (hV (fun x => (W (σ x)).trans x) fun x => row_mem_rowHull W _ x).trans (le_of_eq ?_)⟩
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Separating statistics for inputs with disjoint row hulls. -/
theorem exists_separator [Nonempty S] [Nonempty Y] (W : AVC S X Y) :
    ∃ (η : ℝ) (g : X → X → Y → ℝ), 0 < η ∧ η ≤ 1 ∧ (∀ x x' y, |g x x' y| ≤ 1) ∧
      ∀ x x', x ≠ x' → ¬ (hullGraph W).Adj x x' → ∀ s,
        η ≤ ∑ y, (W s).trans x y * g x x' y ∧ ∑ y, (W s).trans x' y * g x x' y ≤ -η := by
  have hone : ∀ x x', ∃ (η : ℝ) (g : Y → ℝ), 0 < η ∧ (∀ y, |g y| ≤ 1) ∧
      (x ≠ x' → ¬ (hullGraph W).Adj x x' → ∀ s,
        η ≤ ∑ y, (W s).trans x y * g y ∧ ∑ y, (W s).trans x' y * g y ≤ -η) := by
    intro x x'
    by_cases hx : x ≠ x' ∧ ¬ (hullGraph W).Adj x x'
    · obtain ⟨hne, hadj⟩ := hx
      have hdis : Disjoint (rowHull W x') (rowHull W x) := by
        rw [Set.disjoint_iff_inter_eq_empty]
        by_contra h
        exact hadj ⟨hne, by rw [Set.inter_comm]; exact Set.nonempty_iff_ne_empty.mpr h⟩
      obtain ⟨F, u, v, h1, huv, h2⟩ := geometric_hahn_banach_compact_closed (convex_rowHull W x')
        (isCompact_rowHull W x') (convex_rowHull W x) (isCompact_rowHull W x).isClosed hdis
      set e : Y → ℝ := fun y => F (Pi.single y 1) - (u + v) / 2 with he
      have hF : ∀ w : Y → ℝ, ∑ y, w y = 1 → ∑ y, w y * e y = F w - (u + v) / 2 := by
        intro w hw
        have hw' : F w = ∑ y, w y * F (Pi.single y 1) := by
          conv_lhs => rw [show w = ∑ y, w y • (Pi.single y 1 : Y → ℝ) by
            funext z; simp [Finset.sum_apply, Pi.single_apply]]
          rw [map_sum]
          exact Finset.sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul]
        simp only [he, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, hw']
      obtain ⟨c, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y, |e y| ≤ c :=
        ⟨1 + ∑ y, |e y|, by positivity, fun y => by
          have := Finset.single_le_sum (fun y _ => abs_nonneg (e y)) (Finset.mem_univ y)
          linarith⟩
      refine ⟨(v - u) / 2 / c, fun y => e y / c, div_pos (by linarith) hc.1, fun y => ?_,
        fun _ _ s => ?_⟩
      · rw [abs_div, abs_of_pos hc.1, div_le_one hc.1]; exact hc.2 y
      · have hx1 := h2 _ (row_mem_rowHull W s x)
        have hx2 := h1 _ (row_mem_rowHull W s x')
        have e1 := hF _ ((W s).sum_one x)
        have e2 := hF _ ((W s).sum_one x')
        have hdiv : ∀ w : Y → ℝ, ∑ y, w y * (e y / c) = (∑ y, w y * e y) / c := fun w => by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ => by ring
        rw [hdiv, hdiv, e1, e2, ← neg_div]
        exact ⟨div_le_div_of_nonneg_right (by linarith) hc.1.le,
          div_le_div_of_nonneg_right (by linarith) hc.1.le⟩
    · exact ⟨1, 0, one_pos, by simp, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
  choose η g h1 h2 h3 using hone
  have hfin : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ x x', η₀ ≤ η x x' := by
    rcases isEmpty_or_nonempty X with hX | hX
    · exact ⟨1, one_pos, le_rfl, fun x => hX.elim x⟩
    · obtain ⟨p, _, hp⟩ := Finset.exists_min_image (Finset.univ : Finset (X × X))
        (fun p => η p.1 p.2) Finset.univ_nonempty
      exact ⟨min 1 (η p.1 p.2), lt_min one_pos (h1 _ _), min_le_left _ _, fun x x' =>
        (min_le_right _ _).trans (hp (x, x') (Finset.mem_univ _))⟩
  obtain ⟨η₀, h0, h01, hη⟩ := hfin
  refine ⟨η₀, g, h0, h01, h2, fun x x' hne hadj s => ?_⟩
  obtain ⟨a1, a2⟩ := h3 x x' hne hadj s
  exact ⟨(hη x x').trans a1, a2.trans (neg_le_neg (hη x x'))⟩

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
