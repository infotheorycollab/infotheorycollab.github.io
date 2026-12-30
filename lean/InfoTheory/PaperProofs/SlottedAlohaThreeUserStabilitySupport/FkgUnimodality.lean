import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Lean.Util.CollectAxioms

/-! Positive-domain characterization of the ordinary-user throughput region. -/

open Set Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The printed test function `F_a(t)`, used on the positive half-line. -/
def alohaLoadFunction {m : ℕ} (a : Fin m → ℝ) (t : ℝ) : ℝ :=
  t * ∏ j, (1 + a j / t)

/-- The load sum determining the unique critical point of `F_a`. -/
def alohaLoadSum {m : ℕ} (a : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ j, a j / (t + a j)

/-- The ordinary-user idle probability at independent attempt probabilities. -/
def alohaIdleProbability {m : ℕ} (q : Fin m → ℝ) : ℝ := ∏ j, (1 - q j)

/-- The set of idle probabilities attainable while serving the specified rates. -/
def alohaFeasibleIdle {m : ℕ} (a : Fin m → ℝ) : Set ℝ :=
  {t | ∃ q : Fin m → ℝ, (∀ j, 0 ≤ q j ∧ q j ≤ 1) ∧ (∀ j, a j ≤ alohaThroughput q j) ∧
    t = alohaIdleProbability q}

private theorem load_factor_pos {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) {t : ℝ} (ht : 0 < t)
    (j : Fin m) : 0 < 1 + a j / t :=
  add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (ha j) ht.le)

private theorem load_function_pos {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) {t : ℝ} (ht : 0 < t) :
    0 < alohaLoadFunction a t :=
  mul_pos ht (Finset.prod_pos fun j _ => load_factor_pos ha ht j)

private theorem log_load_expansion {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) {t : ℝ} (ht : 0 < t) :
    Real.log (alohaLoadFunction a t) = Real.log t + ∑ j, (Real.log (t + a j) - Real.log t) := by
  have hp : 0 < ∏ j, (1 + a j / t) := Finset.prod_pos fun j _ => load_factor_pos ha ht j
  rw [alohaLoadFunction, Real.log_mul ht.ne' hp.ne', Real.log_prod (fun j _ => (load_factor_pos ha ht j).ne')]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : 1 + a j / t = (t + a j) / t := by field_simp [ht.ne']
  rw [h, Real.log_div (add_pos_of_pos_of_nonneg ht (ha j)).ne' ht.ne']

/-- The exact logarithmic derivative on the positive half-line. -/
theorem aloha_load_log_hasDerivAt {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => Real.log (alohaLoadFunction a x)) (t⁻¹ * (1 - alohaLoadSum a t)) t := by
  have hshift (j : Fin m) : HasDerivAt (fun x => Real.log (x + a j)) (1 / (t + a j)) t :=
    ((hasDerivAt_id' t).add_const (a j)).log (add_pos_of_pos_of_nonneg ht (ha j)).ne'
  have hsum : HasDerivAt (fun x => ∑ j, (Real.log (x + a j) - Real.log x))
      (∑ j, (1 / (t + a j) - t⁻¹)) t :=
    HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) => (hshift j).sub (Real.hasDerivAt_log ht.ne'))
  have hterm (j : Fin m) : 1 / (t + a j) - t⁻¹ = -(t⁻¹ * (a j / (t + a j))) := by
    rw [← one_div]
    field_simp [ht.ne', (add_pos_of_pos_of_nonneg ht (ha j)).ne'] <;> ring
  have hderiv : t⁻¹ + (∑ j, (1 / (t + a j) - t⁻¹)) = t⁻¹ * (1 - alohaLoadSum a t) := by
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum, alohaLoadSum]
    ring
  have hraw := (Real.hasDerivAt_log ht.ne').add hsum
  rw [hderiv] at hraw
  apply hraw.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact log_load_expansion ha hx

private theorem load_sum_strictAntiOn {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    {i : Fin m} (hi : 0 < a i) : StrictAntiOn (alohaLoadSum a) (Ioi 0) := by
  intro x hx y hy hxy
  apply Finset.sum_lt_sum
  · intro j _
    exact div_le_div_of_nonneg_left (ha j) (add_pos_of_pos_of_nonneg hx (ha j)) (by linarith only [hxy])
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    exact div_lt_div_of_pos_left hi (add_pos_of_pos_of_nonneg hx (ha i)) (by linarith only [hxy])

private theorem load_sum_continuousOn {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ContinuousOn (alohaLoadSum a) (Ioi 0) := by
  unfold alohaLoadSum
  refine continuousOn_finsetSum _ fun j _ => ContinuousOn.div continuousOn_const ?_ ?_
  · exact (continuous_id.add continuous_const).continuousOn
  · intro t ht
    exact (add_pos_of_pos_of_nonneg ht (ha j)).ne'

/-- Two positive components give a unique positive solution of the printed
critical-point equation. -/
theorem aloha_load_critical_point {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    {i j : Fin m} (hij : i ≠ j) (hi : 0 < a i) (hj : 0 < a j) :
    ∃! t : ℝ, 0 < t ∧ alohaLoadSum a t = 1 := by
  let lo := min (a i) (a j) / 2
  let hi' := lo + 1 + ∑ k, a k
  have hlo : 0 < lo := div_pos (lt_min hi hj) (by norm_num)
  have hsum : 0 ≤ ∑ k, a k := Finset.sum_nonneg fun k _ => ha k
  have hhi : lo < hi' := by dsimp only [hi']; linarith only [hsum]
  have hsmallI : lo < a i := by
    have := min_le_left (a i) (a j)
    dsimp only [lo]
    linarith only [this, hi]
  have hsmallJ : lo < a j := by
    have := min_le_right (a i) (a j)
    dsimp only [lo]
    linarith only [this, hj]
  have hhalfI : 1 / 2 < a i / (lo + a i) := by
    rw [lt_div_iff₀ (add_pos hlo hi)]
    linarith only [hsmallI]
  have hhalfJ : 1 / 2 < a j / (lo + a j) := by
    rw [lt_div_iff₀ (add_pos hlo hj)]
    linarith only [hsmallJ]
  have hlow : 1 < alohaLoadSum a lo := by
    calc
      _ < a i / (lo + a i) + a j / (lo + a j) := by linarith only [hhalfI, hhalfJ]
      _ = ∑ k ∈ ({i, j} : Finset (Fin m)), a k / (lo + a k) := by rw [Finset.sum_pair hij]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => div_nonneg (ha k) (add_nonneg hlo.le (ha k)))
  have hupper : alohaLoadSum a hi' < 1 := by
    have hpos := hlo.trans hhi
    calc
      _ ≤ ∑ k, a k / hi' := Finset.sum_le_sum fun k _ =>
        div_le_div_of_nonneg_left (ha k) hpos (le_add_of_nonneg_right (ha k))
      _ = (∑ k, a k) / hi' := by rw [Finset.sum_div]
      _ < 1 := (div_lt_one hpos).2 (by dsimp only [hi']; linarith only [hlo])
  have hc : ContinuousOn (alohaLoadSum a) (Icc lo hi') :=
    (load_sum_continuousOn ha).mono fun _ ht => hlo.trans_le ht.1
  obtain ⟨t, ht, hcrit⟩ := intermediate_value_Icc' hhi.le hc ⟨hupper.le, hlow.le⟩
  refine ⟨t, ⟨hlo.trans_le ht.1, hcrit⟩, ?_⟩
  intro u hu
  exact (load_sum_strictAntiOn ha hi).injOn hu.1 (hlo.trans_le ht.1) (hu.2.trans hcrit.symm)

/-- The unique critical point separates strict decrease from strict increase. -/
theorem aloha_load_strict_unimodal {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    {i : Fin m} (hi : 0 < a i) {t : ℝ} (ht : 0 < t) (hcrit : alohaLoadSum a t = 1) :
    StrictAntiOn (alohaLoadFunction a) (Ioc 0 t) ∧ StrictMonoOn (alohaLoadFunction a) (Ici t) := by
  have hanti : StrictAntiOn (fun x => Real.log (alohaLoadFunction a x)) (Ioc 0 t) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun x hx => ?_) (fun x hx => ?_)
    · exact (aloha_load_log_hasDerivAt ha hx.1).continuousAt.continuousWithinAt
    · have hx' : x ∈ Ioo 0 t := by simpa only [interior_Ioc] using hx
      rw [(aloha_load_log_hasDerivAt ha hx'.1).deriv]
      have h := load_sum_strictAntiOn ha hi hx'.1 ht hx'.2
      rw [hcrit] at h
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hx'.1) (sub_neg.mpr h)
  have hmono : StrictMonoOn (fun x => Real.log (alohaLoadFunction a x)) (Ici t) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun x hx => ?_) (fun x hx => ?_)
    · exact (aloha_load_log_hasDerivAt ha (ht.trans_le hx)).continuousAt.continuousWithinAt
    · have hx' : t < x := by simpa only [interior_Ici, mem_Ioi] using hx
      have hx0 := ht.trans hx'
      rw [(aloha_load_log_hasDerivAt ha hx0).deriv]
      have h := load_sum_strictAntiOn ha hi ht hx0 hx'
      rw [hcrit] at h
      exact mul_pos (inv_pos.mpr hx0) (sub_pos.mpr h)
  exact ⟨fun x hx y hy hxy => (Real.log_lt_log_iff (load_function_pos ha hy.1)
    (load_function_pos ha hx.1)).mp (hanti hx hy hxy),
    fun x hx y hy hxy => (Real.log_lt_log_iff (load_function_pos ha (ht.trans_le hx))
      (load_function_pos ha (ht.trans_le hy))).mp (hmono hx hy hxy)⟩

private theorem load_continuousOn {m : ℕ} (a : Fin m → ℝ) : ContinuousOn (alohaLoadFunction a) (Ioi 0) := by
  have hfactor (j : Fin m) : ContinuousOn (fun x : ℝ => 1 + a j / x) (Ioi 0) :=
    continuousOn_const.add (continuousOn_const.div continuousOn_id fun x hx => (show 0 < x from hx).ne')
  unfold alohaLoadFunction
  exact continuousOn_id.mul (continuousOn_finsetProd Finset.univ fun j _ => hfactor j)

private theorem load_above_one {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    {i : Fin m} (hi : 0 < a i) {t : ℝ} (ht : 1 ≤ t) : 1 < alohaLoadFunction a t := by
  have hpos := zero_lt_one.trans_le ht
  have hp : 1 < ∏ j, (1 + a j / t) := by
    simpa using Finset.prod_lt_prod₀ (s := Finset.univ) (f := fun _ : Fin m => (1 : ℝ))
      (g := fun j => 1 + a j / t) (fun _ _ => zero_lt_one)
      (fun j _ => by linarith only [div_nonneg (ha j) hpos.le])
      ⟨i, Finset.mem_univ i, by linarith only [div_pos hi hpos]⟩
  exact ht.trans_lt (by simpa [alohaLoadFunction] using mul_lt_mul_of_pos_left hp hpos)

private theorem load_critical_le {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    {i : Fin m} (hi : 0 < a i) {t u : ℝ} (ht : 0 < t) (hcrit : alohaLoadSum a t = 1) (hu : 0 < u) :
    alohaLoadFunction a t ≤ alohaLoadFunction a u := by
  have hm := aloha_load_strict_unimodal ha hi ht hcrit
  rcases le_total u t with h | h
  · exact hm.1.antitoneOn ⟨hu, h⟩ ⟨ht, le_rfl⟩ h
  · exact hm.2.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h

/-- If the positive-domain minimum is at most one, the right branch attains
the greatest root in the interval from that minimum to one. -/
theorem aloha_load_greatest_root {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    {i : Fin m} (hi : 0 < a i) {t : ℝ} (ht : 0 < t) (hcrit : alohaLoadSum a t = 1)
    (hmin : alohaLoadFunction a t ≤ 1) :
    ∃ r ∈ Ico t 1, alohaLoadFunction a r = 1 ∧
      IsGreatest {u | 0 < u ∧ alohaLoadFunction a u = 1} r ∧
      (∀ u, 0 < u → alohaLoadFunction a u ≤ 1 → u ≤ r) := by
  have ht1 : t < 1 := lt_of_not_ge fun h => (not_lt_of_ge hmin) (load_above_one ha hi h)
  have hc : ContinuousOn (alohaLoadFunction a) (Icc t 1) :=
    (load_continuousOn a).mono fun _ hx => ht.trans_le hx.1
  have h1 := load_above_one ha hi (t := 1) le_rfl
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc ht1.le hc ⟨hmin, h1.le⟩
  have hr1 : r < 1 := by
    refine hr.2.lt_of_ne ?_
    intro h
    rw [h] at hroot
    exact h1.ne' hroot
  have hmax (u : ℝ) (hu : 0 < u) (hFu : alohaLoadFunction a u ≤ 1) : u ≤ r := by
    by_contra! h
    have hmono := (aloha_load_strict_unimodal ha hi ht hcrit).2
    have hstrict := hmono hr.1 (hr.1.trans h.le) h
    rw [hroot] at hstrict
    exact (not_lt_of_ge hFu) hstrict
  exact ⟨r, ⟨hr.1, hr1⟩, hroot, ⟨⟨ht.trans_le hr.1, hroot⟩, fun u hu => hmax u hu.1 hu.2.le⟩, hmax⟩

private theorem load_le_one_at_feasible_idle {m : ℕ} {a q : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hq : ∀ j, 0 ≤ q j ∧ q j ≤ 1) (hrates : ∀ j, a j ≤ alohaThroughput q j)
    {i j : Fin m} (hij : i ≠ j) (hi : 0 < a i) (hj : 0 < a j) :
    0 < alohaIdleProbability q ∧ alohaLoadFunction a (alohaIdleProbability q) ≤ 1 := by
  have hq_lt (k : Fin m) : q k < 1 := by
    by_contra! hk
    have hk1 := le_antisymm (hq k).2 hk
    obtain ⟨l, hlk, hl⟩ : ∃ l, k ≠ l ∧ 0 < a l := by
      by_cases h : k = i
      · exact ⟨j, fun hkj => hij (h.symm.trans hkj), hj⟩
      · exact ⟨i, h, hi⟩
    have hz : (∏ s ∈ Finset.univ.erase l, (1 - q s)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ k⟩) (by simp [hk1])
    have hbad : a l ≤ 0 := by simpa [alohaThroughput, hz] using hrates l
    exact (not_lt_of_ge hbad) hl
  have ht : 0 < alohaIdleProbability q := Finset.prod_pos fun k _ => sub_pos.mpr (hq_lt k)
  have hid (k : Fin m) : alohaIdleProbability q = (1 - q k) * ∏ s ∈ Finset.univ.erase k, (1 - q s) :=
    (Finset.mul_prod_erase Finset.univ (fun s => 1 - q s) (Finset.mem_univ k)).symm
  have hratio (k : Fin m) : 1 + alohaThroughput q k / alohaIdleProbability q = (1 - q k)⁻¹ := by
    have hrest : 0 < ∏ s ∈ Finset.univ.erase k, (1 - q s) :=
      Finset.prod_pos fun s _ => sub_pos.mpr (hq_lt s)
    rw [hid k]
    unfold alohaThroughput
    field_simp [(sub_pos.mpr (hq_lt k)).ne', hrest.ne'] <;> ring
  refine ⟨ht, ?_⟩
  calc
    alohaLoadFunction a (alohaIdleProbability q) ≤ alohaIdleProbability q *
        ∏ k, (1 + alohaThroughput q k / alohaIdleProbability q) := by
      unfold alohaLoadFunction
      apply mul_le_mul_of_nonneg_left _ ht.le
      apply Finset.prod_le_prod₀ (fun k _ => (load_factor_pos ha ht k).le)
      intro k _
      linarith only [div_le_div_of_nonneg_right (hrates k) ht.le]
    _ = 1 := by
      simp_rw [hratio, Finset.prod_inv_distrib]
      exact mul_inv_cancel₀ ht.ne'

/-- A positive root at height one produces the exact persistent-queue rates. -/
theorem aloha_load_root_attainment {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    {t : ℝ} (ht : 0 < t) (hroot : alohaLoadFunction a t = 1) :
    let q := fun j => a j / (t + a j)
    (∀ j, 0 ≤ q j ∧ q j < 1) ∧ alohaIdleProbability q = t ∧ ∀ j, alohaThroughput q j = a j := by
  intro q
  have hden (j : Fin m) : 0 < t + a j := add_pos_of_pos_of_nonneg ht (ha j)
  have hq (j : Fin m) : 0 ≤ q j ∧ q j < 1 := by
    refine ⟨div_nonneg (ha j) (hden j).le, (div_lt_one (hden j)).2 ?_⟩
    linarith only [ht]
  have h1q (j : Fin m) : 1 - q j = t / (t + a j) := by
    dsimp only [q]
    field_simp [(hden j).ne'] <;> ring
  have hInv (j : Fin m) : 1 - q j = (1 + a j / t)⁻¹ := by
    rw [h1q]
    have hh : 1 + a j / t = (t + a j) / t := by field_simp [ht.ne']
    rw [hh, inv_div]
  let R := ∏ j, (1 + a j / t)
  have hR : R ≠ 0 := (Finset.prod_pos fun j _ => load_factor_pos ha ht j).ne'
  have htr : t * R = 1 := hroot
  have hid : alohaIdleProbability q = t := by
    unfold alohaIdleProbability
    simp_rw [hInv, Finset.prod_inv_distrib]
    change R⁻¹ = t
    simpa only [mul_assoc, mul_inv_cancel₀ hR, mul_one, one_mul] using
      (congrArg (fun y : ℝ => y * R⁻¹) htr).symm
  refine ⟨hq, hid, fun j => ?_⟩
  have hrest : (∏ k ∈ Finset.univ.erase j, (1 - q k)) = t + a j := by
    apply mul_left_cancel₀ (sub_pos.mpr (hq j).2).ne'
    rw [Finset.mul_prod_erase Finset.univ (fun k => 1 - q k) (Finset.mem_univ j), ← alohaIdleProbability,
      hid, h1q, div_mul_cancel₀ _ (hden j).ne']
  unfold alohaThroughput
  rw [hrest]
  exact div_mul_cancel₀ _ (hden j).ne'

/-- With two positive rates, membership in the persistent throughput region
is equivalent to the minimum test value being at most one. If feasible, its
greatest root is the largest achievable idle probability. -/
theorem aloha_two_positive_region_and_idle {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    {i j : Fin m} (hij : i ≠ j) (hi : 0 < a i) (hj : 0 < a j) {t : ℝ}
    (ht : 0 < t) (hcrit : alohaLoadSum a t = 1) :
    (a ∈ regionM m ↔ alohaLoadFunction a t ≤ 1) ∧
    (a ∈ regionM m → ∃ r ∈ Ico t 1, alohaLoadFunction a r = 1 ∧
      IsGreatest {u | 0 < u ∧ alohaLoadFunction a u = 1} r ∧ IsGreatest (alohaFeasibleIdle a) r ∧
      (let q := fun k => a k / (r + a k)
       (∀ k, 0 ≤ q k ∧ q k < 1) ∧ alohaIdleProbability q = r ∧ ∀ k, alohaThroughput q k = a k)) := by
  have hforward : a ∈ regionM m → alohaLoadFunction a t ≤ 1 := by
    rintro ⟨_, q, hq, hrates⟩
    have hp := load_le_one_at_feasible_idle ha hq hrates hij hi hj
    exact (load_critical_le ha hi ht hcrit hp.1).trans hp.2
  have hroot (h : alohaLoadFunction a t ≤ 1) := aloha_load_greatest_root ha hi ht hcrit h
  constructor
  · refine ⟨hforward, fun h => ?_⟩
    obtain ⟨r, hr, he, _, _⟩ := hroot h
    obtain ⟨hq, _, hs⟩ := aloha_load_root_attainment ha (ht.trans_le hr.1) he
    exact ⟨ha, fun k => a k / (r + a k), fun k => ⟨(hq k).1, (hq k).2.le⟩, fun k => (hs k).ge⟩
  · intro h
    obtain ⟨r, hr, he, hgreat, hmax⟩ := hroot (hforward h)
    have hq := aloha_load_root_attainment ha (ht.trans_le hr.1) he
    refine ⟨r, hr, he, hgreat, ⟨?_, ?_⟩, hq⟩
    · exact ⟨fun k => a k / (r + a k), fun k => ⟨(hq.1 k).1, (hq.1 k).2.le⟩,
        fun k => (hq.2.2 k).ge, hq.2.1.symm⟩
    · rintro u ⟨q, hq', hs, rfl⟩
      have hu := load_le_one_at_feasible_idle ha hq' hs hij hi hj
      exact hmax _ hu.1 hu.2

private theorem positive_idle_load_lower_bound {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    {t : ℝ} (ht : 0 < t) : t ≤ alohaLoadFunction a t := by
  have hp : 1 ≤ ∏ j, (1 + a j / t) := Finset.one_le_prod₀ fun j _ => by
    linarith only [div_nonneg (ha j) ht.le]
  simpa [alohaLoadFunction] using mul_le_mul_of_nonneg_left hp ht.le

private theorem pair_load_lower_bound {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    {i j : Fin m} (hij : i ≠ j) {t : ℝ} (ht : 0 < t) : a i * a j / t ≤ alohaLoadFunction a t := by
  have hp : (1 + a i / t) * (1 + a j / t) ≤ ∏ k, (1 + a k / t) := by
    have hpair : (∏ k ∈ ({i, j} : Finset (Fin m)), (1 + a k / t)) =
        (1 + a i / t) * (1 + a j / t) := Finset.prod_pair hij
    rw [← hpair]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun k _ => (load_factor_pos ha ht k).le) (fun k _ _ => by
        linarith only [div_nonneg (ha k) ht.le])
  calc
    a i * a j / t = t * (a i / t * (a j / t)) := by field_simp [ht.ne'] <;> ring
    _ ≤ t * ((1 + a i / t) * (1 + a j / t)) := by
      apply mul_le_mul_of_nonneg_left _ ht.le
      exact mul_le_mul (by linarith) (by linarith) (div_nonneg (ha j) ht.le) (load_factor_pos ha ht i).le
    _ ≤ _ := mul_le_mul_of_nonneg_left hp ht.le

/-- With two positive rates, the load function diverges at both ends of its
positive domain. -/
theorem aloha_load_endpoint_limits {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j)
    {i j : Fin m} (hij : i ≠ j) (hi : 0 < a i) (hj : 0 < a j) :
    Tendsto (alohaLoadFunction a) (𝓝[>] 0) atTop ∧ Tendsto (alohaLoadFunction a) atTop atTop := by
  constructor
  · refine tendsto_atTop.2 fun B => ?_
    let d := max B 0 + 1
    have hd : 0 < d := by dsimp only [d]; linarith only [le_max_right B 0]
    have hBd : B ≤ d := by dsimp only [d]; linarith only [le_max_left B 0]
    have hδ : 0 < a i * a j / d := div_pos (mul_pos hi hj) hd
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t < a i * a j / d :=
      nhdsWithin_le_nhds (Iio_mem_nhds hδ)
    have hpositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    filter_upwards [hpositive, he] with t ht0 hsmall
    have hs := (lt_div_iff₀ hd).1 hsmall
    have hB : B ≤ a i * a j / t := (le_div_iff₀ ht0).2 <|
      (mul_le_mul_of_nonneg_right hBd ht0.le).trans (by simpa only [mul_comm t d] using hs.le)
    exact hB.trans (pair_load_lower_bound ha hij ht0)
  · refine tendsto_atTop.2 fun B => ?_
    filter_upwards [eventually_ge_atTop (max B 1)] with t ht
    have hpos : 0 < t := zero_lt_one.trans_le ((le_max_right B 1).trans ht)
    exact ((le_max_left B 1).trans ht).trans (positive_idle_load_lower_bound ha hpos)

private theorem idle_supported_on_one {m : ℕ} {a : Fin m → ℝ} (ha : ∀ j, 0 ≤ a j) (i : Fin m)
    (hz : ∀ j, j ≠ i → a j = 0) :
    (∀ t : ℝ, 0 < t → alohaLoadFunction a t = t + ∑ j, a j) ∧
    (a ∈ regionM m ↔ (∑ j, a j) ≤ 1) ∧
    ((∑ j, a j) ≤ 1 → IsGreatest (alohaFeasibleIdle a) (1 - ∑ j, a j) ∧
      alohaIdleProbability a = 1 - ∑ j, a j ∧ ∀ j, alohaThroughput a j = a j) := by
  have hs : (∑ j, a j) = a i := by
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      exact hz j hji
    · simp
  have hErase : (∏ j ∈ Finset.univ.erase i, (1 - a j)) = 1 :=
    Finset.prod_eq_one fun j hj => by simp [hz j (Finset.mem_erase.mp hj).1]
  have hIdle : alohaIdleProbability a = 1 - ∑ j, a j := by
    unfold alohaIdleProbability
    rw [← Finset.mul_prod_erase Finset.univ (fun j => 1 - a j) (Finset.mem_univ i), hErase, mul_one, hs]
  have hRates (j : Fin m) : alohaThroughput a j = a j := by
    by_cases hj : j = i
    · subst j
      simp [alohaThroughput, hErase]
    · simp [alohaThroughput, hz j hj]
  have haBound (h : (∑ j, a j) ≤ 1) (j : Fin m) : a j ≤ 1 := by
    by_cases hj : j = i
    · exact hj.symm ▸ (hs ▸ h)
    · simp [hz j hj]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    have hp : (∏ j ∈ Finset.univ.erase i, (1 + a j / t)) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [hz j (Finset.mem_erase.mp hj).1]
    unfold alohaLoadFunction
    rw [← Finset.mul_prod_erase Finset.univ (fun j => 1 + a j / t) (Finset.mem_univ i), hp, mul_one, hs]
    field_simp [ht.ne'] <;> ring
  · rintro ⟨_, q, hq, hrate⟩
    rw [hs]
    have hp : (∏ j ∈ Finset.univ.erase i, (1 - q j)) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hq j).2) (fun j _ => by linarith [(hq j).1])
    have hle : alohaThroughput q i ≤ q i := by
      simpa [alohaThroughput] using mul_le_mul_of_nonneg_left hp (hq i).1
    exact (hrate i).trans (hle.trans (hq i).2)
  · intro h
    exact ⟨ha, a, fun j => ⟨ha j, haBound h j⟩, fun j => (hRates j).ge⟩
  · intro h
    refine ⟨⟨⟨a, fun j => ⟨ha j, haBound h j⟩, fun j => (hRates j).ge, hIdle.symm⟩, ?_⟩, hIdle, hRates⟩
    rintro r ⟨q, hq, hrate, rfl⟩
    have hp : (∏ j ∈ Finset.univ.erase i, (1 - q j)) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hq j).2) (fun j _ => by linarith [(hq j).1])
    have hsplit : alohaIdleProbability q + alohaThroughput q i = ∏ j ∈ Finset.univ.erase i, (1 - q j) := by
      unfold alohaIdleProbability alohaThroughput
      rw [← Finset.mul_prod_erase Finset.univ (fun j => 1 - q j) (Finset.mem_univ i)]
      ring
    rw [hs]
    linarith only [hsplit, hp, hrate i]

/-- If at most one offered rate is positive, the region is the unit interval
on that axis, and the greatest idle probability is the unused rate budget. -/
theorem aloha_at_most_one_positive_region_and_idle {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    (ha : ∀ j, 0 ≤ a j) (h₁ : ∀ i j, 0 < a i → 0 < a j → i = j) :
    (∀ t : ℝ, 0 < t → alohaLoadFunction a t = t + ∑ j, a j) ∧
    (a ∈ regionM m ↔ (∑ j, a j) ≤ 1) ∧
    ((∑ j, a j) ≤ 1 → IsGreatest (alohaFeasibleIdle a) (1 - ∑ j, a j) ∧
      alohaIdleProbability a = 1 - ∑ j, a j ∧ ∀ j, alohaThroughput a j = a j) := by
  by_cases hex : ∃ i, 0 < a i
  · obtain ⟨i, hi⟩ := hex
    refine idle_supported_on_one ha i fun j hj => le_antisymm ?_ (ha j)
    exact le_of_not_gt fun hp => hj (h₁ j i hp hi)
  · refine idle_supported_on_one ha ⟨0, hm⟩ fun j _ => le_antisymm ?_ (ha j)
    exact le_of_not_gt fun hp => hex ⟨j, hp⟩

/-- The axis-case rate budget identifies the greatest idle probability with
the measured idle probability whenever the ordinary collision term vanishes. -/
theorem aloha_collision_free_axis_case {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    (ha : ∀ j, 0 ≤ a j) (h₁ : ∀ i j, 0 < a i → 0 < a j → i = j)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (hbudget : a₀ + ∑ j, a j = 1) :
    a ∈ regionM m ∧ IsGreatest (alohaFeasibleIdle a) a₀ ∧ a₀ = 1 - ∑ j, a j := by
  obtain ⟨_, hregion, hmax⟩ := aloha_at_most_one_positive_region_and_idle hm ha h₁
  have hsum : (∑ j, a j) ≤ 1 := by linarith only [ha₀, hbudget]
  have heq : a₀ = 1 - ∑ j, a j := by linarith only [hbudget]
  exact ⟨hregion.mpr hsum, heq.symm ▸ (hmax hsum).1, heq⟩

/-- Maximum independent dominant-user service is the dominant attempt
probability times the greatest feasible ordinary idle probability. -/
theorem aloha_scaled_service_max {m : ℕ} {a : Fin m → ℝ} {r p₁ : ℝ}
    (hr : IsGreatest (alohaFeasibleIdle a) r) (hp₁ : 0 ≤ p₁) :
    IsGreatest ((fun t => p₁ * t) '' alohaFeasibleIdle a) (p₁ * r) := by
  refine ⟨⟨r, hr.1, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact mul_le_mul_of_nonneg_left (hr.2 ht) hp₁

open Lean Elab Command in
run_cmd do
  for n in [``aloha_load_log_hasDerivAt, ``aloha_load_critical_point, ``aloha_load_strict_unimodal,
      ``aloha_load_greatest_root, ``aloha_load_root_attainment, ``aloha_two_positive_region_and_idle,
      ``aloha_load_endpoint_limits, ``aloha_at_most_one_positive_region_and_idle,
      ``aloha_collision_free_axis_case, ``aloha_scaled_service_max] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
