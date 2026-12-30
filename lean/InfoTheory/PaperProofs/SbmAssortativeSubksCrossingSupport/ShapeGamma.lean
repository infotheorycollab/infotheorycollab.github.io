import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Derivatives
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.ShapeLimit
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Interior attainment of the minimum logarithmic derivative of F. -/
open Set Filter Topology Real
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
noncomputable section

def ell (q : ℕ) (x : ℝ) := x * deriv (F q) x / F q x
def gamma (q : ℕ) := sInf (ell q '' Ioo (0:ℝ) 1)

variable {q : ℕ} {x : ℝ} (hq : 3 ≤ q)
include hq

theorem F_pos_unit (hx : x ∈ Ioc (0:ℝ) 1) : 0 < F q x := by
  rw [F_eq]
  exact mul_pos (H_pos (by omega) (unit_domain hq ⟨hx.1.le,hx.2⟩)) (sq_pos_of_pos hx.1)

theorem F_slope (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (F q) (((q:ℝ)-1)/q * (log (1+((q:ℝ)-1)*x) - log (1-x))) x := by
  have h₂ : 2 ≤ q := by omega
  have a := sub_pos.mpr (q_gt h₂)
  have xx := hx.1
  have h := F_deriv h₂ (x := x) ⟨(div_neg_of_neg_of_pos (by norm_num) a).trans_le xx,hx.2⟩
  rw [log_div (by positivity) (sub_pos.mpr hx.2).ne'] at h
  exact h

theorem F_second (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (deriv (F q)) (((q:ℝ)-1) / ((1+((q:ℝ)-1)*x)*(1-x))) x := by
  have h₂ : 2 ≤ q := by omega
  have qp := q_gt h₂
  have qpos := zero_lt_one.trans qp
  have a := sub_pos.mpr qp
  have xx := hx.1
  have h1 : 0 < 1+((q:ℝ)-1)*x := by positivity
  have h2 := sub_pos.mpr hx.2
  have A := ((((hasDerivAt_id' x).const_mul ((q:ℝ)-1)).const_add 1).log h1.ne')
  have B := (((hasDerivAt_id' x).const_sub 1).log h2.ne')
  have hd := (A.sub B).const_mul (((q:ℝ)-1)/q)
  have eq : ∀ᶠ y in 𝓝 x, deriv (F q) y =
      ((q:ℝ)-1)/q * (log (1+((q:ℝ)-1)*y) - log (1-y)) := by
    filter_upwards [Ioo_mem_nhds ((div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) a).trans_le xx)
      hx.2] with y hy
    rw [(F_deriv h₂ hy).deriv,log_div (by linarith [(div_lt_iff₀ a).mp hy.1] :
      1+((q:ℝ)-1)*y ≠ 0) (sub_pos.mpr hy.2).ne']
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  convert hd using 1 <;> try rfl
  simp only [mul_one]
  field_simp
  ring

theorem ell_gt_one (hx : x ∈ Ioo (0:ℝ) 1) : 1 < ell q x := by
  have sub : Icc 0 x ⊆ Ico (0:ℝ) 1 := fun _ hy => ⟨hy.1,hy.2.trans_lt hx.2⟩
  have mono : StrictMonoOn (deriv (F q)) (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun y hy => (F_second hq (sub hy)).continuousAt.continuousWithinAt)
    intro y hy
    have u := sub (interior_subset hy)
    rw [(F_second hq u).deriv]
    have a := sub_pos.mpr (q_gt (show 2 ≤ q by omega))
    have := u.1
    exact div_pos a (mul_pos (by positivity) (sub_pos.mpr u.2))
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope (F q) hx.1 (F_continuous q).continuousOn
    (fun z hz => (F_slope hq (sub (Ioo_subset_Icc_self hz))).differentiableAt.differentiableWithinAt)
  have h := mono (Ioo_subset_Icc_self hy) (right_mem_Icc.mpr hx.1.le) hy.2
  rw [he,F_zero,sub_zero,sub_zero,div_lt_iff₀ hx.1] at h
  rw [ell,lt_div_iff₀ (F_pos_unit hq ⟨hx.1,hx.2.le⟩)]
  linarith

theorem ell_zero : Tendsto (ell q) (𝓝[>] 0) (𝓝 2) := by
  have h₂ : 2 ≤ q := by omega
  have h := (F_second hq (show (0:ℝ) ∈ Ico 0 1 by simp)).tendsto_slope_zero_right
  have hz : deriv (F q) 0 = 0 := by rw [(F_slope hq (by simp : (0:ℝ) ∈ Ico 0 1)).deriv]; simp
  simp only [hz,zero_add,mul_zero,add_zero,sub_zero,mul_one,div_one,smul_eq_mul] at h
  have a := sub_pos.mpr (q_gt h₂)
  have hc := ((H_continuous h₂).continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  have lim := h.div hc.tendsto (by rw [H_zero]; positivity)
  rw [H_zero,show ((q:ℝ)-1)/(((q:ℝ)-1)/2) = 2 by field_simp] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have yp : 0 < y := hy
  simp only [ell,F_eq,Pi.div_apply]
  field_simp <;> ring

theorem ell_one : Tendsto (ell q) (𝓝[<] 1) atTop := by
  have h₂ : 2 ≤ q := by omega
  have qpos := zero_lt_one.trans (q_gt h₂)
  have a := sub_pos.mpr (q_gt h₂)
  have lim : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have c : ContinuousAt (fun x : ℝ => 1-x) 1 := by fun_prop
      simpa using (c.continuousWithinAt (s := Iio 1)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr (show x < 1 from hx)
  have cont : ContinuousAt (fun x : ℝ => log (1+((q:ℝ)-1)*x)) 1 := by
    apply ContinuousAt.log (by fun_prop)
    positivity
  have bot := (tendsto_log_nhdsGT_zero.comp lim)
  have top := tendsto_neg_atTop_iff.mpr bot
  have hd : Tendsto (deriv (F q)) (𝓝[<] 1) atTop := by
    apply (((cont.continuousWithinAt (s := Iio 1)).tendsto.add_atTop top).const_mul_atTop
      (div_pos a qpos)).congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
    rw [(F_slope hq ⟨hy.1.le,hy.2⟩).deriv,sub_eq_add_neg]
    rfl
  have pos := F_pos_unit hq (show (1:ℝ) ∈ Ioc 0 1 by simp)
  have xlim : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  unfold ell
  simpa only [div_eq_mul_inv,id_eq] using
    (xlim.pos_mul_atTop zero_lt_one hd).atTop_mul_pos (inv_pos.mpr pos)
      ((((F_continuous q).continuousAt (x := 1)).continuousWithinAt (s := Iio 1)).tendsto.inv₀ pos.ne')

theorem ell_dip : ∃ x ∈ Ioo (0:ℝ) 1, ell q x < 2 := by
  have h₂ : 2 ≤ q := by omega
  have qa : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hn : -((q:ℝ)-1)*((q:ℝ)-2)/6 < 0 := by nlinarith
  have ev : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨a,ha,neg⟩ := (ev.and
      ((H_deriv h₂).tendsto_slope_zero_right.eventually (gt_mem_nhds hn))).exists
  simp only [zero_add,smul_eq_mul] at neg
  have hlt : H q a < H q 0 := by
    by_contra! hh
    exact not_lt.mpr (mul_nonneg (inv_nonneg.mpr ha.1.le) (sub_nonneg.mpr hh)) neg
  have dif (y : ℝ) (hy : y ∈ Ioo 0 a) :
      HasDerivAt (H q) ((deriv (F q) y * y^2 - F q y * (2*y)) / (y^2)^2) y := by
    have f := F_slope hq (show y ∈ Ico (0:ℝ) 1 from ⟨hy.1.le,hy.2.trans ha.2⟩)
    have d := f.div ((hasDerivAt_id' y).pow 2) (pow_ne_zero _ hy.1.ne')
    rw [f.deriv]
    apply HasDerivAt.congr_of_eventuallyEq _ (f := fun z => F q z / z^2)
    · filter_upwards [eventually_ne_nhds hy.1.ne'] with z hz
      simp [H,hz]
    · simpa [Pi.div_def] using d
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (H q) _ ha.1 (H_continuous h₂).continuousOn dif
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans ha.2⟩
  refine ⟨x,hx',?_⟩
  have neg' := he.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr ha.1))
  have u := hx.1
  rw [div_lt_iff₀ (by positivity),zero_mul] at neg'
  rw [ell,div_lt_iff₀ (F_pos_unit hq ⟨hx.1,hx'.2.le⟩)]
  apply (mul_lt_mul_iff_right₀ u).mp
  linarith

theorem ell_min : ∃ x ∈ Ioo (0:ℝ) 1, IsMinOn (ell q) (Ioo 0 1) x := by
  obtain ⟨y,hy,lt⟩ := ell_dip hq
  obtain ⟨a,ha,hleft⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((ell_zero hq).eventually (lt_mem_nhds lt))
  obtain ⟨b,hb,hright⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((ell_one hq).eventually (eventually_gt_atTop (ell q y)))
  have hya : a ≤ y := by
    by_contra! h
    exact lt_irrefl (ell q y) (hleft (show y ∈ Ioo 0 a from ⟨hy.1,h⟩))
  have hyb : y ≤ b := by
    by_contra! h
    exact lt_irrefl (ell q y) (hright (show y ∈ Ioo b 1 from ⟨h,hy.2⟩))
  have sub : Icc a b ⊆ Ioo (0:ℝ) 1 := fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  have cont : ContinuousOn (ell q) (Icc a b) := by
    intro z hz
    have zz := sub hz
    exact ((continuousAt_id.mul (F_second hq ⟨zz.1.le,zz.2⟩).continuousAt).div
      (F_continuous q).continuousAt (F_pos_unit hq ⟨zz.1,zz.2.le⟩).ne').continuousWithinAt
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn ⟨y,hya,hyb⟩ cont
  refine ⟨x,sub hx,?_⟩
  intro z hz
  have hxy : ell q x ≤ ell q y := hm ⟨hya,hyb⟩
  rcases lt_or_ge z a with h|h
  · exact hxy.trans (le_of_lt (hleft (show z ∈ Ioo 0 a from ⟨hz.1,h⟩)))
  rcases lt_or_ge b z with k|k
  · exact hxy.trans (le_of_lt (hright (show z ∈ Ioo b 1 from ⟨k,hz.2⟩)))
  exact hm ⟨h,k⟩

theorem gamma_attained : ∃ x ∈ Ioo (0:ℝ) 1, ell q x = gamma q := by
  obtain ⟨y,hy,h⟩ := ell_min hq
  have least : IsLeast (ell q '' Ioo (0:ℝ) 1) (ell q y) := by
    refine ⟨mem_image_of_mem _ hy,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact h hz
  exact ⟨y,hy,least.csInf_eq.symm⟩

theorem gamma_le (hx : x ∈ Ioo (0:ℝ) 1) : gamma q ≤ ell q x := by
  unfold gamma
  apply csInf_le _ (mem_image_of_mem _ hx)
  refine ⟨1,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (ell_gt_one hq hz).le

theorem gamma_bounds : 1 < gamma q ∧ gamma q < 2 := by
  obtain ⟨y,hy,e⟩ := gamma_attained hq
  obtain ⟨z,hz,h⟩ := ell_dip hq
  exact ⟨e ▸ ell_gt_one hq hy, (gamma_le hq hz).trans_lt h⟩

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

open Lean InfoTheory.PaperProofs.SbmAssortativeSubksCrossing in
run_cmd do
  for n in #[``gamma_bounds, ``gamma_attained, ``gamma_le] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
