import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.EllipseJ
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.EllipseSym

/-!
# Binary optimality on ellipsoids (Proposition 1)
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

open Noise

variable {d : ℕ}

/-- The ellipsoid `{s : ∑ s_j²/a_j² ≤ 1}` with semiaxes `a`. -/
def ell (a : Fin d → ℝ) : Set (Eu d) := {s | ∑ j, s j ^ 2 / a j ^ 2 ≤ 1}

lemma ell_closed (a : Fin d → ℝ) : IsClosed (ell a) :=
  isClosed_le (by fun_prop) continuous_const

lemma ell_coord {a : Fin d → ℝ} {s : Eu d} (hs : s ∈ ell a) (j : Fin d) : s j ^ 2 / a j ^ 2 ≤ 1 :=
  (Finset.single_le_sum (f := fun j => s j ^ 2 / a j ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j)).trans hs

lemma ell_bdd {a : Fin d → ℝ} (hp : ∀ j, 0 < a j) :
    ∀ x ∈ ell a, ‖x‖ ≤ √(∑ j, a j ^ 2) := fun x hx => by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  have := ell_coord hx j
  rw [Real.norm_eq_abs, sq_abs]
  rwa [div_le_one (by have := hp j; positivity)] at this

lemma ell_neg (a : Fin d → ℝ) (x : Eu d) :
    (LinearIsometryEquiv.neg ℝ : Eu d ≃ₗᵢ[ℝ] Eu d) x ∈ ell a ↔ x ∈ ell a := by
  simp [ell]

lemma ell_fl (a : Fin d → ℝ) (j : Fin d) (x : Eu d) : fl j x ∈ ell a ↔ x ∈ ell a := by
  have : ∀ i, fl j x i ^ 2 = x i ^ 2 := fun i => by rw [fl_apply]; split_ifs <;> ring
  simp only [ell, mem_ofPred_eq, this]

lemma ell_single (a : Fin d → ℝ) (j : Fin d) (r : ℝ) :
    EuclideanSpace.single j r ∈ ell a ↔ r ^ 2 / a j ^ 2 ≤ 1 := by
  have : ∑ i, (EuclideanSpace.single j r : Eu d) i ^ 2 / a i ^ 2 = r ^ 2 / a j ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  simp only [ell, mem_ofPred_eq, this]

/-! ### The gap of an axis pair -/

lemma pr_integral (j : Fin d) (r : ℝ) (f : Eu d → ℝ) : ∫ x, f x ∂(pr j r) =
    (f (EuclideanSpace.single j r) + f (EuclideanSpace.single j (-r))) / 2 := by
  have h : ∀ x : Eu d, Integrable f (Measure.dirac x) := fun x => integrable_dirac (by simp)
  rw [pr, integral_add_measure ((h _).smul_measure (by simp)) ((h _).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

lemma pr_bal (j : Fin d) (r : ℝ) : Bal (pr j r) |r| := by
  have h : ∀ t, |t| = |r| → ∀ᵐ x ∂(Measure.dirac (EuclideanSpace.single j t : Eu d)), ‖x‖ ≤ |r| :=
    fun t ht => by simp [ht]
  rw [Bal, pr, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (h r rfl) _, Measure.ae_smul_measure (h (-r) (abs_neg r)) _⟩

lemma pr_mn (j : Fin d) (r : ℝ) (y : Eu d) :
    (eu d).Mn (pr j r) y = Real.exp (-(r ^ 2 / 2)) * Real.cosh (r * y j) := by
  have h : ∀ t : ℝ, (eu d).den (EuclideanSpace.single j t) y = t * y j - t ^ 2 / 2 := fun t => by
    simp only [den, eu_ip, EuclideanSpace.inner_single_left]
    simp; ring
  rw [Mn, pr_integral, h, h, Real.cosh_eq, sub_eq_neg_add, Real.exp_add, sub_eq_neg_add,
    Real.exp_add, neg_mul]
  simp only [even_two.neg_pow]
  ring

lemma pr_dv (j : Fin d) (r : ℝ) (s : Eu d) :
    (eu d).Dv (pr j r) s = ‖s‖ ^ 2 / 2 + r ^ 2 / 2 - Jc r (s j) := by
  have h : ∀ z : Eu d, (eu d).lg (pr j r) (s + z) =
      -(r ^ 2 / 2) + Real.log (Real.cosh (r * (s j + z j))) := fun z => by
    rw [lg, pr_mn, Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]
    rfl
  have hc : Continuous fun t : ℝ => Real.log (Real.cosh (r * (s j + t))) :=
    (lc_cont r).comp (by fun_prop : Continuous fun t : ℝ => s j + t)
  have hm : AEMeasurable (fun z : Eu d => z j) (stdGaussian (Eu d)) := by fun_prop
  have hi : Integrable (fun z : Eu d => Real.log (Real.cosh (r * (s j + z j))))
      (stdGaussian (Eu d)) := by
    have := lc_int r (s j)
    rw [← eu_coord j] at this
    exact (integrable_map_measure hc.aestronglyMeasurable hm).mp this
  have hJ : ∫ z : Eu d, Real.log (Real.cosh (r * (s j + z j))) ∂(stdGaussian (Eu d)) =
      Jc r (s j) := by
    rw [Jc, show gaussianReal 0 1 = _ from (eu_coord j).symm,
      integral_map hm hc.aestronglyMeasurable]
  simp only [Dv, eu_ip, eu_γ, h]
  rw [integral_add (integrable_const _) hi, hJ, real_inner_self_eq_norm_sq]
  simp; ring

/-- The gap `|s|²/2 - J_r(s_j)` up to its constant. -/
lemma pr_gap (j : Fin d) (r : ℝ) (s : Eu d) :
    (eu d).gap (pr j r) s = ‖s‖ ^ 2 / 2 - Jc r (s j) - r ^ 2 / 2 + Jc r r := by
  rw [gap_eq (pr_bal j r), pr_integral, pr_dv, pr_dv, pr_dv]
  have h1 : ∀ t : ℝ, ‖(EuclideanSpace.single j t : Eu d)‖ ^ 2 = t ^ 2 := fun t => by simp
  have h2 : ∀ t : ℝ, (EuclideanSpace.single j t : Eu d) j = t := fun t => by simp
  rw [h1, h1, h2, h2, Jc_even]
  ring

lemma pr_mem {j : Fin d} {r : ℝ} {K : Set (Eu d)} (hKm : MeasurableSet K) (h : (pr j r) Kᶜ = 0) :
    EuclideanSpace.single j r ∈ K := by
  by_contra hc
  have h1 : (Measure.dirac (EuclideanSpace.single j r : Eu d)) Kᶜ = 1 := by
    rw [Measure.dirac_apply' _ hKm.compl]; simp [hc]
  simp [pr, h1] at h

lemma pr_supp {j : Fin d} {r : ℝ} {K : Set (Eu d)} (hKm : MeasurableSet K)
    (h1 : EuclideanSpace.single j r ∈ K) (h2 : EuclideanSpace.single j (-r) ∈ K) :
    (pr j r) Kᶜ = 0 := by
  simp [pr, Measure.dirac_apply' _ hKm.compl, h1, h2]

lemma pr_support (j : Fin d) (r : ℝ) :
    (pr j r).support = {EuclideanSpace.single j r, EuclideanSpace.single j (-r)} := by
  have hh : ∀ x : Eu d, ((2⁻¹ : ℝ≥0∞) • Measure.dirac x).support = {x} := fun x => by
    ext z
    rw [Measure.mem_support_iff_forall]
    constructor
    · intro h
      by_contra hz
      have := h {x}ᶜ (isOpen_compl_singleton.mem_nhds hz)
      simp at this
    · rintro rfl U hU
      have : z ∈ U := mem_of_mem_nhds hU
      simp [Measure.dirac_apply_of_mem this]
  rw [pr, Measure.support_add, hh, hh]; rfl

/-! ### The criterion -/

section
variable {n : ℕ} {a : Fin (n + 2) → ℝ}

/-- Points of the ellipsoid: norm at a given first coordinate. -/
lemma ell_norm (ha : Antitone a) (hp : ∀ j, 0 < a j) {s : Eu (n + 2)} (hs : s ∈ ell a) :
    ∃ θ, 0 ≤ θ ∧ θ ≤ 1 ∧ s 0 ^ 2 = θ * a 0 ^ 2 ∧ ‖s‖ ^ 2 ≤ θ * a 0 ^ 2 + (1 - θ) * a 1 ^ 2 := by
  have h0 := hp 0
  have h1 := hp 1
  have hθ : s 0 ^ 2 = s 0 ^ 2 / a 0 ^ 2 * a 0 ^ 2 := by field_simp
  refine ⟨s 0 ^ 2 / a 0 ^ 2, by positivity, ell_coord hs 0, hθ, ?_⟩
  have hs' : ∑ j, s j ^ 2 / a j ^ 2 ≤ 1 := hs
  rw [Fin.sum_univ_succ] at hs'
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, ← hθ]
  have h2 : ∑ i : Fin (n + 1), s i.succ ^ 2 ≤ (∑ i : Fin (n + 1), s i.succ ^ 2 / a i.succ ^ 2) * a 1 ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 := hp i.succ
    have h4 : a i.succ ≤ a 1 := ha (by
      rw [show (1 : Fin (n + 2)) = Fin.succ 0 from rfl]; exact Fin.succ_le_succ_iff.mpr (Fin.zero_le i))
    calc s i.succ ^ 2 = s i.succ ^ 2 / a i.succ ^ 2 * a i.succ ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  nlinarith [sq_nonneg (a 1)]

/-- For the longest-axis pair, nonpositivity of the gap is the endpoint test. -/
theorem pr_opt_iff (ha : Antitone a) (hp : ∀ j, 0 < a j) :
    (eu (n + 2)).IsOpt (ell a) (pr 0 (a 0)) ↔
      a 1 ^ 2 / 2 ≤ a 0 ^ 2 / 2 - Jc (a 0) (a 0) + Jc (a 0) 0 := by
  have hKm := (ell_closed a).measurableSet
  have h0 := hp 0
  constructor
  · intro h
    have h1 : EuclideanSpace.single 1 (a 1) ∈ ell a := by
      rw [ell_single, div_self]; have := hp 1; positivity
    have := gap_nonpos_of_opt hKm (ell_bdd hp) h h1
    rw [pr_gap] at this
    simp at this
    linarith
  · intro h
    refine opt_of_gap (ell_bdd hp) (pr_supp hKm ?_ ?_) fun s hs => ?_
    · rw [ell_single, div_self (by positivity)]
    · rw [ell_single, even_two.neg_pow, div_self (by positivity)]
    · obtain ⟨θ, t0, t1, e1, e2⟩ := ell_norm ha hp hs
      have h3 := (Jc_chord h0 h0 t0 t1 e1).1
      rw [pr_gap]
      nlinarith

lemma opt_axis (ha : Antitone a) (hp : ∀ j, 0 < a j) {j : Fin (n + 2)} {r : ℝ} (hr : 0 < r)
    (h : (eu (n + 2)).IsOpt (ell a) (pr j r)) : pr j r = pr 0 (a 0) := by
  have hKm := (ell_closed a).measurableSet
  have h0 := hp 0
  have hrj : r ≤ a j := by
    have := (ell_single a j r).mp (pr_mem hKm h.supp)
    rw [div_le_one (by have := hp j; positivity)] at this
    exact le_of_sq_le_sq this (hp j).le
  have hja : a j ≤ a 0 := ha (Fin.zero_le j)
  have h1 : EuclideanSpace.single 0 (a 0) ∈ ell a := by
    rw [ell_single, div_self]; positivity
  have hg := gap_nonpos_of_opt hKm (ell_bdd hp) h h1
  rw [pr_gap] at hg
  by_cases hj : j = 0
  · subst hj
    simp at hg
    have hl := Jc_lip hr hrj
    have : r = a 0 := by
      by_contra hne
      have : r < a 0 := lt_of_le_of_ne hrj hne
      nlinarith [mul_pos (sub_pos.mpr this) (sub_pos.mpr this)]
    rw [this]
  · exfalso
    simp [hj] at hg
    have := Jc_zero_lt hr hr
    nlinarith

end

/-- **Proposition 1.**  Let `d ≥ 2` and let `K ⊂ ℝ^d` be the ellipsoid with semiaxes
`a₁ ≥ a₂ ≥ ⋯ ≥ a_d > 0`.  A law supported on exactly two points achieves capacity on `K` in standard
Gaussian noise if and only if it is the equiprobable pair `±a₁e₁` and
`a₂²/2 ≤ a₁²/2 - J_{a₁}(a₁) + J_{a₁}(0)`. -/
theorem binary_criterion (hd : 2 ≤ d) (a : Fin d → ℝ) (ha : Antitone a) (hp : ∀ j, 0 < a j)
    (μ : Measure (Eu d)) (h2 : μ.support.ncard = 2) :
    (eu d).IsOpt (ell a) μ ↔ μ = pr ⟨0, by omega⟩ (a ⟨0, by omega⟩) ∧
      a ⟨1, by omega⟩ ^ 2 / 2 ≤ a ⟨0, by omega⟩ ^ 2 / 2 -
        Jc (a ⟨0, by omega⟩) (a ⟨0, by omega⟩) + Jc (a ⟨0, by omega⟩) 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  change _ ↔ μ = pr 0 (a 0) ∧ a 1 ^ 2 / 2 ≤ a 0 ^ 2 / 2 - Jc (a 0) (a 0) + Jc (a 0) 0
  constructor
  · intro h
    haveI := h.prob
    have hKm := (ell_closed a).measurableSet
    obtain ⟨j, r, hr, rfl⟩ := two_pt_axis h2 (opt_map hKm (ell_bdd hp) h _ (ell_neg a))
      fun j => opt_map hKm (ell_bdd hp) h _ (ell_fl a j)
    have e := opt_axis ha hp hr h
    rw [e] at h ⊢
    exact ⟨rfl, (pr_opt_iff ha hp).mp h⟩
  · rintro ⟨rfl, h⟩
    exact (pr_opt_iff ha hp).mpr h

/-- The longest-axis pair is a law supported on exactly two points. -/
lemma pr_ncard (j : Fin d) {r : ℝ} (hr : r ≠ 0) : (pr j r).support.ncard = 2 := by
  rw [pr_support, ncard_pair]
  intro h
  have := congrArg (fun z : Eu d => z j) h
  simp at this
  exact hr (self_eq_neg.mp this)

/-- With a repeated longest axis no two-point law achieves capacity. -/
theorem no_binary_of_repeated (hd : 2 ≤ d) (a : Fin d → ℝ) (ha : Antitone a) (hp : ∀ j, 0 < a j)
    (he : a ⟨0, by omega⟩ = a ⟨1, by omega⟩) (μ : Measure (Eu d)) (h2 : μ.support.ncard = 2) :
    ¬ (eu d).IsOpt (ell a) μ := fun h => by
  have h1 := ((binary_criterion hd a ha hp μ h2).mp h).2
  rw [← he] at h1
  linarith [Jc_zero_lt (hp ⟨0, by omega⟩) (hp ⟨0, by omega⟩)]

/-- The right side of the test for `0 < a < 1`:
`0 < (1-a²)a²/2 ≤ a²/2 - J_a(a) + J_a(0) < a²/2`. -/
theorem test_bounds {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    0 < (1 - a ^ 2) * a ^ 2 / 2 ∧ (1 - a ^ 2) * a ^ 2 / 2 ≤ a ^ 2 / 2 - Jc a a + Jc a 0 ∧
      a ^ 2 / 2 - Jc a a + Jc a 0 < a ^ 2 / 2 := by
  have h2 : a ^ 2 < 1 := by nlinarith
  refine ⟨by have := sub_pos.mpr h2; positivity, ?_, ?_⟩
  · have := Jc_sub_le h0 h0.le; nlinarith
  · linarith [Jc_zero_lt h0 h0]

/-- **Unused minor-axis contacts.**  On a planar ellipse at equality in the test the equiprobable
pair `±a e₁` is optimal, and the contact set consists of the four points `±a e₁`, `±b e₂`. -/
theorem equality_contacts {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (he : b ^ 2 / 2 = a ^ 2 / 2 - Jc a a + Jc a 0) :
    (eu 2).IsOpt (ell ![a, b]) (pr 0 a) ∧
      (pr (0 : Fin 2) a).support = {EuclideanSpace.single 0 a, EuclideanSpace.single 0 (-a)} ∧
      (eu 2).contacts (ell ![a, b]) (pr 0 a) =
        {EuclideanSpace.single 0 a, EuclideanSpace.single 0 (-a),
          EuclideanSpace.single 1 b, EuclideanSpace.single 1 (-b)} := by
  have h0 : 0 < a := hb.trans_le hba
  have ha : Antitone ![a, b] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hp : ∀ j, 0 < ![a, b] j := by intro j; fin_cases j <;> simp [h0, hb]
  refine ⟨(pr_opt_iff (n := 0) (a := ![a, b]) ha hp).mpr (by simpa using he.le), pr_support _ _, ?_⟩
  have hv : ∀ s : Eu 2, ‖s‖ ^ 2 = s 0 ^ 2 + s 1 ^ 2 := fun s => by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ext s
  simp only [contacts, mem_ofPred_eq, pr_gap, hv, mem_insert_iff, mem_singleton_iff]
  have hs2 : s ∈ ell ![a, b] ↔ s 0 ^ 2 / a ^ 2 + s 1 ^ 2 / b ^ 2 ≤ 1 := by
    simp [ell, Fin.sum_univ_two]
  have hext : ∀ (j : Fin 2) (r : ℝ), s = EuclideanSpace.single j r ↔
      s 0 = (EuclideanSpace.single j r : Eu 2) 0 ∧ s 1 = (EuclideanSpace.single j r : Eu 2) 1 :=
    fun j r => by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; ext i; fin_cases i; exacts [h1, h2]
  rw [hs2, hext, hext, hext, hext]
  have v1 : ∀ r : ℝ, (EuclideanSpace.single 0 r : Eu 2) 0 = r := fun r => by simp
  have v2 : ∀ r : ℝ, (EuclideanSpace.single 0 r : Eu 2) 1 = 0 := fun r => by simp
  have v3 : ∀ r : ℝ, (EuclideanSpace.single 1 r : Eu 2) 0 = 0 := fun r => by simp
  have v4 : ∀ r : ℝ, (EuclideanSpace.single 1 r : Eu 2) 1 = r := fun r => by simp
  simp only [v1, v2, v3, v4]
  constructor
  · rintro ⟨hK, hg⟩
    set θ := s 0 ^ 2 / a ^ 2 with hθ
    have e1 : s 0 ^ 2 = θ * a ^ 2 := by rw [hθ]; field_simp
    have t0 : 0 ≤ θ := by positivity
    have t2 : 0 ≤ s 1 ^ 2 / b ^ 2 := by positivity
    have t1 : θ ≤ 1 := by linarith
    have e2 : s 1 ^ 2 = s 1 ^ 2 / b ^ 2 * b ^ 2 := by field_simp
    have e3 : s 1 ^ 2 ≤ (1 - θ) * b ^ 2 := by
      rw [e2]; gcongr; linarith
    obtain ⟨c1, c2⟩ := Jc_chord h0 h0 t0 t1 e1
    rcases eq_or_lt_of_le t0 with h | h
    · rw [← h, zero_mul] at e1
      have s0 : s 0 = 0 := by simpa using e1
      rw [s0] at hg
      have : s 1 ^ 2 = b ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h' | h' <;> tauto
    · rcases eq_or_lt_of_le t1 with h' | h'
      · rw [h', one_mul] at e1
        rw [h'] at e3
        have s1 : s 1 = 0 := by nlinarith [sq_nonneg (s 1)]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp e1 with h'' | h'' <;> tauto
      · exfalso
        have := c2 h h'
        nlinarith
  · have hJ : ∀ x, Jc a (-x) = Jc a x := Jc_even a
    have ha0 : a ≠ 0 := h0.ne'
    have hb0 : b ≠ 0 := hb.ne'
    rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩) <;> rw [h, h']
    · exact ⟨by simp [ha0], by ring⟩
    · exact ⟨by simp [ha0], by rw [hJ]; ring⟩
    · exact ⟨by simp [hb0], by linarith⟩
    · exact ⟨by simp [hb0], by linarith [even_two.neg_pow b]⟩

/-- Equality is attained for every `0 < a < 1` by a minor semiaxis `0 < b < a`. -/
theorem equality_exists {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∃ b, 0 < b ∧ b < a ∧ b ^ 2 / 2 = a ^ 2 / 2 - Jc a a + Jc a 0 := by
  obtain ⟨c1, c2, c3⟩ := test_bounds h0 h1
  set c := a ^ 2 / 2 - Jc a a + Jc a 0 with hc
  have hpos : 0 < c := c1.trans_le c2
  refine ⟨√(2 * c), Real.sqrt_pos.mpr (by linarith), ?_, ?_⟩
  · rw [Real.sqrt_lt' h0]; linarith
  · rw [Real.sq_sqrt (by linarith)]; ring

end InfoTheory.PaperProofs.PolygonalGaussianSupport
