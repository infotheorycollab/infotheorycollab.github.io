import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitEdge
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A single minimizer of H witnesses strict excess over the quadratic baseline
simultaneously for all signed powers. This avoids differentiating an infinite series. -/
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology Real
variable {q : ℕ} {t c x p d : ℝ}

theorem strict_witness (hq : 3 ≤ q) :
    ∃ x ∈ Icc (0:ℝ) 1, ∀ t ∈ domain q, t < 1 → H q x < H q (t*x) := by
  have h₂ : 2 ≤ q := by omega
  have hz := unit_domain hq (left_mem_Icc.mpr zero_le_one)
  obtain ⟨x,hx,hm⟩ := (show IsCompact (domain q) from isCompact_Icc).exists_isMinOn
    ⟨0,hz⟩ (H_continuous h₂).continuousOn
  have hs (y : ℝ) (hy : y ∈ domain q) (he : H q y ≤ H q x) : x = y :=
    (H_strict h₂).eq_of_isMinOn hm (fun z hz => he.trans (hm hz)) hx hy
  have hp : 0 < x := by
    by_contra! hn
    have e := H_signed_le hq hz hx hn
    rw [zero_mul] at e
    have hx0 := hs 0 hz e
    subst x
    have ha : (2:ℝ) < q := by exact_mod_cast hq
    have hb := sub_pos.mpr (q_gt h₂)
    have hd := (hm.isLocalMin (Icc_mem_nhds
      (div_neg_of_neg_of_pos (by norm_num) hb) zero_lt_one)).deriv_eq_zero
    rw [(H_deriv h₂).deriv] at hd
    have : 0 < ((q:ℝ)-1)*((q:ℝ)-2) := mul_pos hb (sub_pos.mpr ha)
    linarith
  refine ⟨x,⟨hp.le,hx.2⟩,fun u hu hu' => ?_⟩
  exact lt_of_not_ge fun h => (mul_lt_of_lt_one_left hp hu').ne'
    (hs _ (scale_domain hq hu hx) h)

theorem maxR_strict_baseline (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p < 1)
    (ht : t ∈ domain q) (hu : t < 1) (hn : t ≠ 0) :
    pathR q c p t 0 < maxR q c p t := by
  obtain ⟨x,hx,he⟩ := strict_witness hq
  have hs (k : ℕ) : R q c (t^(k+1)) 0 < R q c (t^(k+1)) x := by
    have hu' : t^(k+1) < 1 := (le_abs_self _).trans_lt (by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg _) (path_abs_lt hq ht hu) (by omega))
    rw [R_zero (show 2 ≤ q by omega) hc, R,
      lt_div_iff₀ (H_offset_pos hq hc (unit_domain hq hx))]
    exact mul_lt_mul_of_pos_left (add_lt_add_left (he _ (pow_domain hq ht _) hu') _)
      (sq_pos_of_ne_zero (pow_ne_zero _ hn))
  refine lt_of_lt_of_le ?_ (pathR_le_maxR hq hc hp hp' ht hx)
  exact Summable.tsum_lt_tsum (i := 0)
    (fun k => mul_le_mul_of_nonneg_left (hs k).le (pow_nonneg hp k))
    (mul_lt_mul_of_pos_left (hs 0) (by simp))
    (pathR_summable hq hc hp hp' ht (left_mem_Icc.mpr zero_le_one))
    (pathR_summable hq hc hp hp' ht hx)

theorem edge_strict (hq : 3 ≤ q) (ht : t ∈ domain q) (hu : t < 1) (hn : t ≠ 0) :
    t^2 < maxR q 0 0 t := by
  have h := maxR_strict_baseline hq le_rfl le_rfl zero_lt_one ht hu hn
  rwa [pathR_edge,R_zero (show 2 ≤ q by omega) le_rfl] at h

theorem maxR_hybrid_lt (hq : 3 ≤ q) (hc : 0 < c) (hp : 0 ≤ p) (hp' : p < 1)
    (ht : t ∈ domain q) (hu : t < 1) (hn : t ≠ 0) :
    maxR q c p t < maxR q 0 p t := by
  obtain ⟨x,hx,he⟩ := maxR_attained hq hc.le hp hp' ht
  have h₂ : 2 ≤ q := by omega
  have hx' := unit_domain hq hx
  let A := H q x
  let B := c*((q:ℝ)-1)/2
  have ha : 0 < A := H_pos h₂ hx'
  have hb : 0 < B := half_pos (mul_pos hc (sub_pos.mpr (q_gt h₂)))
  have hid : (A+B)*pathR q c p t x =
      A*pathR q 0 p t x + B*pathR q c p t 0 := by
    unfold pathR
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← ((pathR_summable hq le_rfl hp hp' ht hx).mul_left _).tsum_add
        ((pathR_summable hq hc.le hp hp' ht (left_mem_Icc.mpr zero_le_one)).mul_left _)]
    apply tsum_congr
    intro k
    rw [R_zero h₂ hc.le,R,R,zero_mul,zero_div,add_zero,add_zero]
    change (A+B)*(p^k*((t^(k+1))^2*(H q (t^(k+1)*x)+B)/(A+B))) =
      A*(p^k*((t^(k+1))^2*H q (t^(k+1)*x)/A)) + B*(p^k*(t^(k+1))^2)
    field_simp
    <;> ring
  have h := maxR_strict_baseline hq hc.le hp hp' ht hu hn
  rw [he] at hid
  apply lt_of_lt_of_le _ (pathR_le_maxR hq le_rfl hp hp' ht hx)
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith only [hid,mul_lt_mul_of_pos_left h hb]

theorem geom_series (hu : 0 ≤ x) (hv : x < 1) (hp : 0 ≤ p) (hp' : p < 1) :
    HasSum (fun k : ℕ => p^k * x^(k+1)) (x / (1-p*x)) := by
  have h := (hasSum_geometric_of_lt_one (mul_nonneg hp hu)
    ((mul_le_of_le_one_right hp hv.le).trans_lt hp')).mul_right x
  simpa only [mul_pow,pow_succ,mul_assoc,div_eq_inv_mul] using h

theorem maxR_baseline_gap (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p < 1)
    (ht : t ∈ domain q) (hu : t < 1) (hn : t ≠ 0) :
    t^2 / (1-p*t^2) < maxR q c p t := by
  have h := maxR_strict_baseline hq hc hp hp' ht hu hn
  unfold pathR at h
  have e (k : ℕ) : (t^(k+1))^2 = (t^2)^(k+1) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp only [R_zero (show 2 ≤ q by omega) hc, e] at h
  rwa [(geom_series (sq_nonneg t) ((sq_lt_one_iff_abs_lt_one _).mpr (path_abs_lt hq ht hu))
    hp hp').tsum_eq] at h

private theorem R_late_gap (hq : 3 ≤ q) (ht : t ∈ domain q) (hu : t < 1) (hn : t ≠ 0)
    (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ k : ℕ, R q 0 (t^(k+1)) x < maxR q 0 0 t ^ (k+1) := by
  have h₂ : 2 ≤ q := by omega
  let η := maxR q 0 0 t
  have ha : 0 < η := (sq_pos_of_ne_zero hn).trans (edge_strict hq ht hu hn)
  have hb : t^2/η < 1 := (div_lt_one ha).mpr (edge_strict hq ht hu hn)
  have hx' := unit_domain hq hx
  have h0 := H_pos h₂ hx'
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (sq_nonneg t) ha.le) hb
  have hl := (H_continuous h₂).continuousAt.tendsto.comp
    ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one (path_abs_lt hq ht hu)).mul_const x)
  have hh := hg.mul hl
  rw [zero_mul] at hh
  obtain ⟨n,hn',he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hh.eventually (gt_mem_nhds h0))).exists
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn'
  refine ⟨k, ?_⟩
  change (t^2/η)^(k+1) * H q (t^(k+1)*x) < H q x at he
  rw [div_pow,← pow_mul,Nat.mul_comm,pow_mul,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos ha _)] at he
  rw [R,zero_mul,zero_div,add_zero,add_zero,div_lt_iff₀ h0,mul_comm _ (H q x)]
  exact he

theorem maxR_edge_gap (hq : 3 ≤ q) (hp : 0 < p) (hp' : p < 1)
    (ht : t ∈ domain q) (hu : t < 1) (hn : t ≠ 0) :
    maxR q 0 p t < maxR q 0 0 t / (1 - p * maxR q 0 0 t) := by
  obtain ⟨x,hx,he⟩ := maxR_attained hq le_rfl hp.le hp' ht
  obtain ⟨k,hk⟩ := R_late_gap hq ht hu hn hx
  have hg := geom_series ((sq_nonneg _).trans (edge_lower hq ht)) (edge_upper hq ht hu) hp.le hp'
  rw [← he, ← hg.tsum_eq]
  exact Summable.tsum_lt_tsum (i := k)
    (fun j => mul_le_mul_of_nonneg_left (R_pow_le hq le_rfl ht (unit_domain hq hx) (j+1))
      (pow_nonneg hp.le j))
    (mul_lt_mul_of_pos_left hk (pow_pos hp k))
    (pathR_summable hq le_rfl hp.le hp' ht hx) hg.summable
run_cmd do
  for result in #[``maxR_edge_gap, ``maxR_baseline_gap, ``maxR_hybrid_lt, ``edge_strict] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
