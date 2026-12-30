import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.ShapeLimit
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Derivatives
import Mathlib.Analysis.Convex.Deriv

/-! Single-edge bounds for signed inputs on the one-heavy line. -/
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology Real
variable {q : ℕ} {t c x p d : ℝ}

def pathMultiplier (q : ℕ) (c d p t : ℝ) := (d - p) * maxR q c p t

theorem path_abs_lt (hq : 3 ≤ q) (ht : t ∈ domain q) (hu : t < 1) : |t| < 1 := by
  have a : (3:ℝ) ≤ q := by exact_mod_cast hq
  have b := ((domain_iff (show 2 ≤ q by omega)).mp ht).1
  exact abs_lt.mpr ⟨by nlinarith,hu⟩

theorem scale_domain (hq : 3 ≤ q) (ht : t ∈ domain q) (hx : x ∈ domain q) :
    t*x ∈ domain q := by
  have hq₂ : 2 ≤ q := by omega
  have a := ((domain_iff hq₂).mp ht).1
  have b := ((domain_iff hq₂).mp hx).1
  apply (domain_iff hq₂).mpr
  constructor
  · rcases le_total 0 x with h|h
    · nlinarith [mul_le_mul_of_nonneg_right a h, hx.2]
    rcases le_total 0 t with k|k
    · nlinarith [mul_le_mul_of_nonneg_right b k, ht.2]
    · have := mul_nonneg (sub_pos.mpr (q_gt hq₂)).le (mul_nonneg_of_nonpos_of_nonpos k h)
      linarith
  · have h := mul_le_mul (domain_abs hq ht) (domain_abs hq hx) (abs_nonneg _) zero_le_one
    rw [← abs_mul, one_mul] at h
    linarith [le_abs_self (t*x)]

private theorem H_nonpos_input (hq : 3 ≤ q) (hx : x ∈ domain q) (hn : x ≤ 0) :
    H q 0 - x/3 ≤ H q x := by
  rcases hn.eq_or_lt with rfl | h
  · simp
  have h₂ : 2 ≤ q := by omega
  have hz := unit_domain (q := q) hq (left_mem_Icc.mpr zero_le_one)
  have hs := (H_strict h₂).convexOn.slope_le_of_hasDerivAt hx hz h (H_deriv h₂)
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
  have a : (3:ℝ) ≤ q := by exact_mod_cast hq
  have b : 2 ≤ ((q:ℝ)-1)*((q:ℝ)-2) := by nlinarith
  linarith [mul_le_mul_of_nonpos_right b h.le]

theorem H_signed_le (hq : 3 ≤ q) (ht : t ∈ domain q) (hx : x ∈ domain q)
    (hn : x ≤ 0) : H q (t*x) ≤ H q x := by
  have h₂ : 2 ≤ q := by omega
  have hz := unit_domain (q := q) hq (left_mem_Icc.mpr zero_le_one)
  have h0 := H_nonpos_input hq hx hn
  rcases le_total 0 t with hp | hp
  · have h := (H_strict h₂).convexOn.2 hx hz hp (sub_nonneg.mpr ht.2)
      (show t+(1-t)=1 by ring)
    simp only [smul_eq_mul, mul_zero, add_zero] at h
    linarith [mul_le_mul_of_nonneg_left (by linarith : H q 0 ≤ H q x) (sub_nonneg.mpr ht.2)]
  have a : (3:ℝ) ≤ q := by exact_mod_cast hq
  have ht' : -(1/2:ℝ) ≤ t := by nlinarith [((domain_iff h₂).mp ht).1]
  have hq' := zero_lt_one.trans (q_gt h₂)
  have hb : log q ≤ (q:ℝ)/2 := by
    have h := log_le_sub_one_of_pos (half_pos hq')
    rw [log_div hq'.ne' (by norm_num)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hx' := mul_nonneg_of_nonpos_of_nonpos hp hn
  have hh := H_chord h₂ (show t*x ∈ Icc (0:ℝ) 1 from ⟨hx', (scale_domain hq ht hx).2⟩)
  rw [H_zero] at h0
  linarith [mul_le_mul_of_nonneg_left hb hx', mul_le_mul_of_nonpos_right ht' hn]

private theorem F_scale_strict (hq : 3 ≤ q) (ht : t ∈ domain q) (hu : t < 1)
    (hx : x ∈ Ioc (0:ℝ) 1) : F q (t*x) < F q x := by
  have h₂ : 2 ≤ q := by omega
  rcases le_total 0 t with hp | hp
  · exact F_strict h₂ ⟨mul_nonneg hp hx.1.le, (scale_domain hq ht
      (unit_domain hq (Ioc_subset_Icc_self hx))).2⟩ (Ioc_subset_Icc_self hx)
      (mul_lt_of_lt_one_left hx.1 hu)
  have a : (3:ℝ) ≤ q := by exact_mod_cast hq
  have b := ((domain_iff h₂).mp ht).1
  have a' := sub_pos.mpr (q_gt h₂)
  have hm : StrictMonoOn (fun y => F q y - F q (t*y)) (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((F_continuous q).sub
      ((F_continuous q).comp (continuous_const.mul continuous_id))).continuousOn
    intro y hy
    rw [interior_Icc] at hy
    have h1 := sub_pos.mpr hy.2
    have h2 : 1-y ≤ 1+((q:ℝ)-1)*(t*y) := by nlinarith [mul_le_mul_of_nonneg_right b hy.1.le]
    have h3 : 1-t*y < 1+((q:ℝ)-1)*y := by nlinarith [(abs_lt.mp (path_abs_lt hq ht hu)).1, hy.1]
    have h4 : 1 ≤ 1-t*y := by nlinarith [hy.1]
    have ht' : t*y ∈ Ioo (-1/((q:ℝ)-1)) 1 :=
      ⟨(div_lt_iff₀ a').mpr (by linarith), by linarith⟩
    have hy' : y ∈ Ioo (-1/((q:ℝ)-1)) 1 :=
      ⟨(div_neg_of_neg_of_pos (by norm_num) a').trans hy.1, hy.2⟩
    have hd := (F_deriv h₂ hy').sub ((F_deriv h₂ ht').comp y ((hasDerivAt_id' y).const_mul t))
    change 0 < deriv (F q - F q ∘ (fun z => t*z)) y
    rw [hd.deriv]
    have h5 := h1.trans_le h2
    have h6 := zero_lt_one.trans_le h4
    have h7 := log_lt_log (div_pos h6 h5) ((div_le_div_of_nonneg_left h6.le h1 h2).trans_lt ((div_lt_div_iff_of_pos_right h1).mpr h3))
    rw [log_div h6.ne' h5.ne', ← neg_sub, ← log_div h5.ne' h6.ne'] at h7
    have h8 : log ((1+((q:ℝ)-1)*(t*y))/(1-t*y)) ≤ 0 := by
      apply log_nonpos (div_nonneg h5.le h6.le)
      apply (div_le_one h6).mpr
      nlinarith [mul_nonpos_of_nonneg_of_nonpos a'.le (by linarith : t*y ≤ 0)]
    have k := mul_le_mul_of_nonpos_right (abs_lt.mp (path_abs_lt hq ht hu)).1.le h8
    have w := div_pos a' (zero_lt_one.trans (q_gt h₂))
    linarith [mul_lt_mul_of_pos_left (k.trans_lt (by simpa using h7)) w]
  have he := hm (left_mem_Icc.mpr zero_le_one) (Ioc_subset_Icc_self hx) hx.1
  simp only [mul_zero,sub_self,sub_pos] at he
  exact he

theorem pathR_edge (q : ℕ) (c t x : ℝ) : pathR q c 0 t x = R q c t x := by
  unfold pathR
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

theorem edge_lower (hq : 3 ≤ q) (ht : t ∈ domain q) :
    t^2 ≤ maxR q 0 0 t := by
  have h := pathR_le_maxR hq le_rfl le_rfl zero_lt_one ht (left_mem_Icc.mpr zero_le_one)
  rwa [pathR_edge, R_zero (show 2 ≤ q by omega) le_rfl] at h

theorem edge_upper (hq : 3 ≤ q) (ht : t ∈ domain q) (hu : t < 1) :
    maxR q 0 0 t < 1 := by
  obtain ⟨x,hx,he⟩ := maxR_attained hq le_rfl le_rfl zero_lt_one ht
  rw [← he, pathR_edge]
  have h₂ : 2 ≤ q := by omega
  rcases hx.1.eq_or_lt with hh | hp
  · rw [← hh, R_zero h₂ le_rfl]
    exact (sq_lt_one_iff_abs_lt_one _).mpr (path_abs_lt hq ht hu)
  have hF : 0 < F q x := by
    rw [F_eq]; exact mul_pos (H_pos h₂ (unit_domain hq hx)) (pow_pos hp 2)
  simpa only [R_original hp.ne',zero_mul,zero_div,add_zero] using
    (show F q (t*x) / F q x < 1 from (div_lt_one hF).mpr (F_scale_strict hq ht hu ⟨hp,hx.2⟩))

theorem R_le_edge (hq : 3 ≤ q) (hc : 0 ≤ c) (ht : t ∈ domain q) (hx : x ∈ domain q) :
    R q c t x ≤ maxR q 0 0 t := by
  have h₂ : 2 ≤ q := by omega
  have h0 : t^2 * H q (t*x) ≤ maxR q 0 0 t * H q x := by
    rcases le_total x 0 with hn | hn
    · exact mul_le_mul (edge_lower hq ht) (H_signed_le hq ht hx hn)
        (H_pos h₂ (scale_domain hq ht hx)).le ((sq_nonneg t).trans (edge_lower hq ht))
    · have h := pathR_le_maxR hq le_rfl le_rfl zero_lt_one ht
        (show x ∈ Icc (0:ℝ) 1 from ⟨hn,hx.2⟩)
      rw [pathR_edge,R,zero_mul,zero_div,add_zero,add_zero,div_le_iff₀ (H_pos h₂ hx)] at h
      exact h
  have h1 : 0 ≤ c*((q:ℝ)-1)/2 :=
    div_nonneg (mul_nonneg hc (sub_nonneg.mpr (q_gt h₂).le)) (by norm_num)
  rw [R, div_le_iff₀ (H_offset_pos hq hc hx), mul_add, mul_add]
  exact add_le_add h0 (mul_le_mul_of_nonneg_right (edge_lower hq ht) h1)

theorem R_nonnegative (hq : 3 ≤ q) (hc : 0 ≤ c) (ht : t ∈ domain q)
    (hx : x ∈ domain q) : 0 ≤ R q c t x :=
  div_nonneg (mul_nonneg (sq_nonneg _) (H_offset_pos hq hc (scale_domain hq ht hx)).le)
    (H_offset_pos hq hc hx).le

theorem R_comp (hq : 3 ≤ q) (hc : 0 ≤ c) {u : ℝ} (hu : u ∈ domain q)
    (hx : x ∈ domain q) (t : ℝ) : R q c (u*t) x = R q c t (u*x) * R q c u x := by
  have h := H_offset_pos hq hc (scale_domain hq hu hx)
  have h' := H_offset_pos hq hc hx
  unfold R
  rw [show u*t*x = t*(u*x) by ring]
  generalize H q (u*x) + c*((q:ℝ)-1)/2 = A at h ⊢
  field_simp
  <;> ring

theorem R_pow_le (hq : 3 ≤ q) (hc : 0 ≤ c) (ht : t ∈ domain q) (hx : x ∈ domain q)
    (k : ℕ) : R q c (t^k) x ≤ maxR q 0 0 t ^ k := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero,R,one_pow,one_mul,one_mul,div_self (H_offset_pos hq hc hx).ne']
  | succ k ih =>
    have h := pow_domain hq ht k
    rw [pow_succ,pow_succ',R_comp hq hc h hx]
    exact mul_le_mul (R_le_edge hq hc ht (scale_domain hq h hx)) ih
      (R_nonnegative hq hc h hx) ((sq_nonneg _).trans (edge_lower hq ht))
run_cmd do
  for result in #[``R_pow_le, ``R_le_edge, ``H_signed_le, ``edge_upper, ``edge_lower, ``path_abs_lt, ``R_comp, ``R_nonnegative, ``pathMultiplier] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
