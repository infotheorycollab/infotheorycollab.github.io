import InfoTheory.PaperProofs.CausalRdGaussMarkovSupport.SemiLogEntropy

/-!
# One-shot quantization bound for semi-log-convex densities, via Laguerre cells
-/

open MeasureTheory Filter Real
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.CausalRdGaussMarkov
namespace GM
open TG

/-- `η(t) ≤ s t + e^{-s-1}` for every `s`. -/
lemma eta_le (s : ℝ) {t : ℝ} (ht : 0 ≤ t) : negMulLog t ≤ s * t + exp (-s - 1) := by
  rcases eq_or_lt_of_le ht with h | h
  · rw [← h]; simp [(exp_pos _).le]
  · have h1 := add_one_le_exp (-s - 1 - log t)
    have h2 : t * exp (-s - 1 - log t) = exp (-s - 1) := by
      rw [exp_sub, exp_log h]; field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 h.le
    rw [h2] at h3; simp only [negMulLog]; nlinarith

/-- A sub-density bounded by one with finite second moment has integrable `-r log r`. -/
lemma eta_integrable {r : ℝ → ℝ} (h0 : ∀ x, 0 ≤ r x) (h1 : ∀ x, r x ≤ 1) (hi : Integrable r)
    (h2 : Integrable fun x => x ^ 2 * r x) : Integrable fun x => negMulLog (r x) := by
  have hg : Integrable fun x : ℝ => exp (-1 * x ^ 2) * exp (-1) :=
    (integrable_exp_neg_mul_sq one_pos).mul_const _
  refine (h2.add hg).mono' (continuous_negMulLog.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_eq_abs, abs_of_nonneg (negMulLog_nonneg (h0 x) (h1 x))]
  refine (eta_le (x ^ 2) (h0 x)).trans (le_of_eq ?_)
  simp only [Pi.add_apply]; rw [← exp_add]; congr 2; ring

lemma negMulLog_scale (P t : ℝ) : negMulLog (P * t) = P * negMulLog t + negMulLog P * t := by
  rw [negMulLog_mul]; ring

/-- Entropy bound on a single convex cell, unnormalized. -/
lemma cell_real {ρ g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (hρ : ∀ x, ρ x = exp (g x - x ^ 2 / 2))
    (h1 : ∀ x, ρ x ≤ 1) (i0 : Integrable ρ) (i2 : Integrable fun x => x ^ 2 * ρ x) {D : ℝ}
    (hD : 0 < D) {C : Set ℝ} (hC : Convex ℝ C) (hCm : MeasurableSet C) {q : ℝ} (hq : 0 < q) (y : ℝ) :
    (∫ x in C, negMulLog (ρ x)) + (∫ x in C, ρ x) * (Hslope D * D)
      + ∫ x in C, ρ x ≤ (∫ x in C, ρ x * (-log q + Hslope D * (x - y) ^ 2))
        + Hmax D * (∫ x in C, ρ x) + q := by
  have hρ0 : ∀ x, 0 < ρ x := fun x => by rw [hρ]; exact exp_pos _
  have ie := eta_integrable (fun x => (hρ0 x).le) h1 i0 i2
  have i1 : Integrable fun x => x * ρ x := by
    refine (i0.add i2).mono' (aestronglyMeasurable_id.mul i0.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (hρ0 x)]
    simp only [Pi.add_apply]
    have h2 : |x| ≤ 1 + x ^ 2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1)]
    have := mul_le_mul_of_nonneg_right h2 (hρ0 x).le
    linarith
  set Q := ∫ x in C, ρ x with hQ
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => (hρ0 x).le
  rcases eq_or_lt_of_le hQ0 with h | h
  · have hz : volume.restrict C = 0 := by
      rw [Measure.restrict_eq_zero]
      by_contra hcon
      have : 0 < ∫ x in C, ρ x := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => (hρ0 x).le)
          i0.integrableOn]
        have : Function.support ρ = Set.univ := by ext x; simp [(hρ0 x).ne']
        rw [this, Set.univ_inter]; exact pos_iff_ne_zero.2 hcon
      rw [← hQ, ← h] at this; exact lt_irrefl _ this
    rw [hz, ← h]; simp [hq.le]
  set p : ℝ → ℝ := C.indicator fun x => exp ((g x - log Q) - x ^ 2 / 2) with hp
  have hpC : ∀ x, exp ((g x - log Q) - x ^ 2 / 2) = Q⁻¹ * ρ x := by
    intro x; rw [hρ, show g x - log Q - x ^ 2 / 2 = -log Q + (g x - x ^ 2 / 2) by ring, exp_add,
      exp_neg, exp_log h]
  have e : ∀ f : ℝ → ℝ, (fun x => f x * p x) = C.indicator fun x => Q⁻¹ * (f x * ρ x) := by
    intro f; funext x; rw [hp]
    by_cases hx : x ∈ C
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hpC]; ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have e0 : p = C.indicator fun x => Q⁻¹ * ρ x := by
    have := e fun _ => 1; simpa using this
  have I : ∀ f : ℝ → ℝ, ∫ x, f x * p x = Q⁻¹ * ∫ x in C, f x * ρ x := by
    intro f; rw [e, integral_indicator hCm, integral_const_mul]
  have eη : (fun x => negMulLog (p x))
      = C.indicator fun x => Q⁻¹ * (negMulLog (ρ x) - negMulLog Q * (Q⁻¹ * ρ x)) := by
    funext x; rw [e0]
    by_cases hx : x ∈ C
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have h2 := negMulLog_scale Q (Q⁻¹ * ρ x)
      rw [mul_inv_cancel_left₀ h.ne'] at h2
      rw [h2]; field_simp; ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, negMulLog_zero]
  have ieC : Integrable fun x => negMulLog (p x) := by
    rw [eη]
    exact (lin2 (F := fun x => Q⁻¹ * (negMulLog (ρ x) - negMulLog Q * (Q⁻¹ * ρ x))) (a := Q⁻¹)
      (b := -(Q⁻¹ * negMulLog Q * Q⁻¹)) ie i0 fun x => by ring).1.indicator hCm
  have hp1 : ∫ x, p x = 1 := by
    have := I fun _ => 1
    simp only [one_mul] at this
    rw [this, ← hQ]; field_simp
  have hg' : ConvexOn ℝ C fun x => g x - log Q := by
    have := (hg.subset (Set.subset_univ C) hC).add_const (-log Q)
    have e : (g + fun _ => -log Q) = fun x => g x - log Q := by
      funext x; simp only [Pi.add_apply]; ring
    rw [e] at this; exact this
  obtain ⟨hv, hH⟩ := semilog_entropy hC hCm hg' hp
    (by rw [e0]; exact (i0.const_mul _).indicator hCm)
    (by rw [e fun x => x ^ 2]; exact (i2.const_mul _).indicator hCm) ieC hp1
  set v := (∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2 with hvdef
  have hH2 := hH.trans (Hmax_le_line hD hv)
  have hHQ : ∫ x in C, negMulLog (ρ x) = Q * (∫ x, negMulLog (p x)) + negMulLog Q := by
    rw [eη, integral_indicator hCm, (lin2 (F := fun x => Q⁻¹ * (negMulLog (ρ x)
      - negMulLog Q * (Q⁻¹ * ρ x))) (a := Q⁻¹) (b := -(Q⁻¹ * negMulLog Q * Q⁻¹)) ie.integrableOn
      i0.integrableOn fun x => by ring).2, ← hQ]
    field_simp; ring
  have hvQ : Q * v ≤ ∫ x in C, ρ x * (x - y) ^ 2 := by
    have h2 : ∫ x in C, ρ x * (x - y) ^ 2 = (∫ x in C, x ^ 2 * ρ x) - 2 * y * (∫ x in C, x * ρ x)
        + y ^ 2 * Q := by
      rw [(lin3 (F := fun x => ρ x * (x - y) ^ 2) (a := 1) (b := -2 * y) (c := y ^ 2)
        i2.integrableOn i1.integrableOn i0.integrableOn fun x => by ring).2]; ring
    have h3 := I fun x => x ^ 2
    have h4 := I fun x => x
    have h5 : (∫ x in C, x ^ 2 * ρ x) = Q * ∫ x, x ^ 2 * p x := by rw [h3]; field_simp
    have h6 : (∫ x in C, x * ρ x) = Q * ∫ x, x * p x := by rw [h4]; field_simp
    rw [h2, h5, h6, hvdef]
    nlinarith [mul_nonneg hQ0 (sq_nonneg ((∫ x, x * p x) - y))]
  have hlog : negMulLog Q ≤ -log q * Q + q - Q := by
    have h2 := log_le_sub_one_of_pos (div_pos hq h)
    rw [log_div hq.ne' h.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hQ0
    have h4 : Q * (q / Q - 1) = q - Q := by field_simp
    rw [h4] at h3; simp only [negMulLog]; nlinarith
  have hcost : ∫ x in C, ρ x * (-log q + Hslope D * (x - y) ^ 2)
      = -log q * Q + Hslope D * ∫ x in C, ρ x * (x - y) ^ 2 := by
    have i3 : Integrable fun x => ρ x * (x - y) ^ 2 :=
      (lin3 (F := fun x => ρ x * (x - y) ^ 2) (a := 1) (b := -2 * y) (c := y ^ 2) i2 i1 i0
        fun x => by ring).1
    rw [(lin2 (F := fun x => ρ x * (-log q + Hslope D * (x - y) ^ 2)) (a := -log q)
      (b := Hslope D) i0.integrableOn i3.integrableOn fun x => by ring).2]
  have h7 := mul_le_mul_of_nonneg_left hH2 hQ0
  have h8 := mul_le_mul_of_nonneg_left hvQ (Hslope_pos hD).le
  rw [hHQ, hcost]
  nlinarith

section Cells
variable {ι : Type*} (y q : ι → ℝ) (m₀ : ℝ) (e : ι → ℕ)

/-- Laguerre cost of assigning `x` to the value `y i` of probability `q i`. -/
noncomputable def cost (i : ι) (x : ℝ) : ℝ := -log (q i) + m₀ * (x - y i) ^ 2

/-- Laguerre cell, ties broken by the injection `e`. -/
def cell (i : ι) : Set ℝ := {x | ∀ j, cost y q m₀ i x ≤ cost y q m₀ j x ∧
  (e j < e i → cost y q m₀ i x < cost y q m₀ j x)}

lemma cost_combo {i j : ι} {a b s t : ℝ} (hst : s + t = 1) :
    cost y q m₀ i (s * a + t * b) - cost y q m₀ j (s * a + t * b)
      = s * (cost y q m₀ i a - cost y q m₀ j a) + t * (cost y q m₀ i b - cost y q m₀ j b) := by
  have : t = 1 - s := by linarith
  subst this; unfold cost; ring

lemma convex_cell (i : ι) : Convex ℝ (cell y q m₀ e i) := by
  intro a ha b hb s t hs ht hst j
  have h := cost_combo y q m₀ (i := i) (j := j) (a := a) (b := b) hst
  simp only [smul_eq_mul]
  have h1 := mul_nonneg hs (sub_nonneg.2 (ha j).1)
  have h2 := mul_nonneg ht (sub_nonneg.2 (hb j).1)
  refine ⟨by nlinarith, fun hj => ?_⟩
  have h3 := sub_pos.2 ((ha j).2 hj)
  have h4 := sub_pos.2 ((hb j).2 hj)
  rcases eq_or_lt_of_le hs with h0 | h0
  · have : t = 1 := by linarith
    subst this; rw [← h0] at h ⊢; nlinarith
  · nlinarith [mul_pos h0 h3, mul_nonneg ht h4.le]

lemma measurable_cost (i : ι) : Measurable (cost y q m₀ i) := by unfold cost; fun_prop

lemma measurableSet_cell [Countable ι] (i : ι) : MeasurableSet (cell y q m₀ e i) := by
  have : cell y q m₀ e i = ⋂ j, ({x | cost y q m₀ i x ≤ cost y q m₀ j x} ∩
      {x | e j < e i → cost y q m₀ i x < cost y q m₀ j x}) := by
    ext x; simp [cell]
  rw [this]
  refine MeasurableSet.iInter fun j => (measurableSet_le (measurable_cost y q m₀ i)
    (measurable_cost y q m₀ j)).inter ?_
  by_cases h : e j < e i
  · simp only [h, forall_const]
    exact measurableSet_lt (measurable_cost y q m₀ i) (measurable_cost y q m₀ j)
  · simp [h]

lemma disjoint_cell (he : Function.Injective e) : Pairwise (Function.onFun Disjoint (cell y q m₀ e)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hj
  rcases lt_trichotomy (e i) (e j) with h | h | h
  · exact absurd ((hj i).2 h) (not_lt.2 (hi j).1)
  · exact hij (he h)
  · exact absurd ((hi j).2 h) (not_lt.2 (hj i).1)

lemma cover_cell (hm : 0 ≤ m₀) (hq : ∀ i, 0 < q i) (hs : Summable q) [Nonempty ι] :
    ⋃ i, cell y q m₀ e i = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  set c := cost y q m₀ j₀ x
  set S := {j | cost y q m₀ j x ≤ c}
  have hfin : S.Finite := by
    have h1 := hs.tendsto_cofinite_zero.eventually_lt_const (exp_pos (-c))
    refine (Filter.eventually_cofinite.1 h1).subset fun j hj => ?_
    have h2 : -log (q j) ≤ c := by
      have : 0 ≤ m₀ * (x - y j) ^ 2 := by positivity
      have h3 : cost y q m₀ j x ≤ c := hj
      unfold cost at h3; linarith
    simp only [Set.mem_setOf_eq, not_lt]
    rw [← exp_log (hq j)]; exact exp_le_exp.2 (by linarith)
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image S (fun j => toLex (cost y q m₀ j x, e j)) hfin
    ⟨j₀, le_refl c⟩
  refine Set.mem_iUnion.2 ⟨i, fun j => ?_⟩
  by_cases hj : j ∈ S
  · have h1 := hmin j hj
    rw [Prod.Lex.toLex_le_toLex] at h1
    rcases h1 with h1 | ⟨h1, h2⟩
    · exact ⟨h1.le, fun _ => h1⟩
    · exact ⟨h1.le, fun h3 => absurd h2 (not_le.2 h3)⟩
  · have h1 : c < cost y q m₀ j x := not_le.1 hj
    have h2 : cost y q m₀ i x ≤ c := hi
    exact ⟨by linarith, fun _ => by linarith⟩

end Cells

/-- **One-shot quantization bound.**  Let `ρ` be a semi-log-convex sub-density bounded by one, and
let `q_i > 0` have the same total mass.  Then, with `u₀ = H_max(D)` and slope `m₀`,
`∫ -ρ log ρ + m₀ D P ≤ ∫ ρ · min_i (-log q_i + m₀ (x-y_i)²) + u₀ P`; the sign of `u₀` is split so
that both sides are in `ℝ≥0∞`. -/
theorem laguerre_bound {ρ g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (hρ : ∀ x, ρ x = exp (g x - x ^ 2 / 2)) (h1 : ∀ x, ρ x ≤ 1) (i0 : Integrable ρ)
    (i2 : Integrable fun x => x ^ 2 * ρ x) {D : ℝ} (hD : 0 < D) {ι : Type*} [Countable ι]
    {y q : ι → ℝ} (hq : ∀ i, 0 < q i) (hq1 : ∀ i, q i ≤ 1) (hs : HasSum q (∫ x, ρ x)) :
    (∫⁻ x, ENNReal.ofReal (negMulLog (ρ x)))
        + ENNReal.ofReal (Hslope D * D + max (-Hmax D) 0) * ENNReal.ofReal (∫ x, ρ x)
      ≤ (∫⁻ x, ENNReal.ofReal (ρ x) * ⨅ i, ENNReal.ofReal (cost y q (Hslope D) i x))
        + ENNReal.ofReal (max (Hmax D) 0) * ENNReal.ofReal (∫ x, ρ x) := by
  have hρ0 : ∀ x, 0 < ρ x := fun x => by rw [hρ]; exact exp_pos _
  have hm := (Hslope_pos hD).le
  have hP : 0 < ∫ x, ρ x := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hρ0 x).le) i0]
    have : Function.support ρ = Set.univ := by ext x; simp [(hρ0 x).ne']
    rw [this]; simp
  have hne : Nonempty ι := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have := hs.tsum_eq; rw [tsum_empty] at this; linarith
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  set C := cell y q (Hslope D) e with hCdef
  have hCm : ∀ i, MeasurableSet (C i) := measurableSet_cell y q _ e
  have hCd := disjoint_cell y q (Hslope D) e he
  have hCu := cover_cell y q (Hslope D) e hm hq hs.summable
  have hcost0 : ∀ i x, 0 ≤ cost y q (Hslope D) i x := fun i x =>
    add_nonneg (neg_nonneg.2 (log_nonpos (hq i).le (hq1 i))) (mul_nonneg hm (sq_nonneg _))
  have split : ∀ f : ℝ → ℝ≥0∞, ∫⁻ x, f x = ∑' i, ∫⁻ x in C i, f x := by
    intro f
    rw [← lintegral_iUnion hCm hCd, hCu, setLIntegral_univ]
  have ie := eta_integrable (fun x => (hρ0 x).le) h1 i0 i2
  have i1 : Integrable fun x => x * ρ x := by
    refine (i0.add i2).mono' (aestronglyMeasurable_id.mul i0.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (hρ0 x)]
    simp only [Pi.add_apply]
    have h2 : |x| ≤ 1 + x ^ 2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1)]
    have := mul_le_mul_of_nonneg_right h2 (hρ0 x).le
    linarith
  have icost : ∀ i, Integrable fun x => ρ x * cost y q (Hslope D) i x := by
    intro i
    exact (lin3 (F := fun x => ρ x * cost y q (Hslope D) i x) (a := Hslope D)
      (b := -2 * y i * Hslope D) (c := Hslope D * y i ^ 2 - log (q i)) i2 i1 i0
      fun x => by unfold cost; ring).1
  -- per-cell inequality in `ℝ≥0∞`
  have cellE : ∀ i, (∫⁻ x in C i, ENNReal.ofReal (negMulLog (ρ x)))
        + ENNReal.ofReal (Hslope D * D + max (-Hmax D) 0) * (∫⁻ x in C i, ENNReal.ofReal (ρ x))
        + (∫⁻ x in C i, ENNReal.ofReal (ρ x))
      ≤ (∫⁻ x in C i, ENNReal.ofReal (ρ x) * ⨅ i, ENNReal.ofReal (cost y q (Hslope D) i x))
        + ENNReal.ofReal (max (Hmax D) 0) * (∫⁻ x in C i, ENNReal.ofReal (ρ x))
        + ENNReal.ofReal (q i) := by
    intro i
    have hinf : ∫⁻ x in C i, ENNReal.ofReal (ρ x) * ⨅ i, ENNReal.ofReal (cost y q (Hslope D) i x)
        = ∫⁻ x in C i, ENNReal.ofReal (ρ x * cost y q (Hslope D) i x) := by
      refine setLIntegral_congr_fun (hCm i) fun x hx => ?_
      rw [ENNReal.ofReal_mul (hρ0 x).le]
      congr 1
      exact le_antisymm (iInf_le _ i) (le_iInf fun j => ENNReal.ofReal_le_ofReal (hx j).1)
    have a1 : 0 ≤ ∫ x in C i, negMulLog (ρ x) :=
      integral_nonneg fun x => negMulLog_nonneg (hρ0 x).le (h1 x)
    have a2 : 0 ≤ ∫ x in C i, ρ x := integral_nonneg fun x => (hρ0 x).le
    have a3 : 0 ≤ ∫ x in C i, ρ x * cost y q (Hslope D) i x :=
      integral_nonneg fun x => mul_nonneg (hρ0 x).le (hcost0 i x)
    have a4 : 0 ≤ Hslope D * D := mul_nonneg hm hD.le
    have a5 : 0 ≤ max (-Hmax D) 0 := le_max_right _ _
    have a6 : 0 ≤ max (Hmax D) 0 := le_max_right _ _
    rw [hinf, ← ofReal_integral_eq_lintegral_ofReal ie.integrableOn
        (Eventually.of_forall fun x => negMulLog_nonneg (hρ0 x).le (h1 x)),
      ← ofReal_integral_eq_lintegral_ofReal i0.integrableOn
        (Eventually.of_forall fun x => (hρ0 x).le),
      ← ofReal_integral_eq_lintegral_ofReal (icost i).integrableOn
        (Eventually.of_forall fun x => mul_nonneg (hρ0 x).le (hcost0 i x)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul a6,
      ← ENNReal.ofReal_add a1 (by positivity), ← ENNReal.ofReal_add (by positivity) a2,
      ← ENNReal.ofReal_add a3 (by positivity), ← ENNReal.ofReal_add (by positivity) (hq i).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have key := cell_real hg hρ h1 i0 i2 hD (convex_cell y q (Hslope D) e i) (hCm i) (hq i) (y i)
    have hsplit : max (Hmax D) 0 - max (-Hmax D) 0 = Hmax D := by
      rcases le_total 0 (Hmax D) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    change _ ≤ (∫ x in C i, ρ x * cost y q (Hslope D) i x) + _ + _ at key
    set Q := ∫ x in C i, ρ x
    have : max (Hmax D) 0 * Q - max (-Hmax D) 0 * Q = Hmax D * Q := by rw [← sub_mul, hsplit]
    nlinarith
  have hsum := ENNReal.tsum_le_tsum cellE
  simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, ← split] at hsum
  have hρP : ∫⁻ x, ENNReal.ofReal (ρ x) = ENNReal.ofReal (∫ x, ρ x) :=
    (ofReal_integral_eq_lintegral_ofReal i0 (Eventually.of_forall fun x => (hρ0 x).le)).symm
  have hqP : ∑' i, ENNReal.ofReal (q i) = ENNReal.ofReal (∫ x, ρ x) := by
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => (hq i).le) hs.summable]
  rw [hρP, hqP] at hsum
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hsum

end GM
end InfoTheory.PaperProofs.CausalRdGaussMarkov
