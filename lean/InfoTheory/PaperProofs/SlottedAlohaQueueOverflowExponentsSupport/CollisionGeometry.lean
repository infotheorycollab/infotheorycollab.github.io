import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.ArcTests
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-! Collision certificates can be shrunk strictly, including both endpoint controls. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
open Real Filter Set Topology

variable {x y a b p q r s t : ℝ}
def J (a b r s x y : ℝ) := M x a * M y b * (1-r*σ x-s*σ y)
def T (a b p q x : ℝ) := ∃ y, 1 ≤ y ∧ J a b p 0 x y ≤ 1 ∧ J a b (p*(1-q)) (q*(1-p)) x y ≤ 1

lemma cast_T (h : 1 < x) (ha : 0 < a) (hb : 0 < b) (hp : p ∈ Icc (0:ℝ) 1) :
    T a b p q x ↔ ∃ t, Test x a b p q t := by
  rw [coordinate h ha hb hp]
  simp [T,J]

lemma mix (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s ≤ 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < 1-r*σ x-s*σ y := by
  unfold σ
  by_cases he : r = 0
  · by_cases hf : s = 0
    · simp [he,hf]
    rw [he,zero_mul,sub_zero];nlinarith [mul_pos (hs.lt_of_ne (Ne.symm hf)) (inv_pos.mpr hy)]
  nlinarith [mul_pos (hr.lt_of_ne (Ne.symm he)) (inv_pos.mpr hx),mul_nonneg hs (inv_pos.mpr hy).le]

lemma probs (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    0 ≤ p*(1-q) ∧ 0 ≤ q*(1-p) ∧ p*(1-q)+q*(1-p) ≤ 1 :=
  ⟨mul_nonneg hp.1 (sub_nonneg.mpr hq.2),mul_nonneg hq.1 (sub_nonneg.mpr hp.2),
    by nlinarith [mul_nonneg hp.1 hq.1,mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)]⟩

lemma strict_M (ha : a ∈ Ioo (0:ℝ) 1) (hx : 1 < x) (ht : t ∈ Ioo (0:ℝ) 1) :
    M (x^t) a < M x a ^ t := by
  have h := (Real.strictConcaveOn_rpow ht.1 ht.2).2 (mem_Ici.mpr zero_le_one)
    (mem_Ici.mpr (zero_lt_one.trans hx).le) hx.ne (sub_pos.mpr ha.2) ha.1 (by ring)
  simp only [smul_eq_mul,one_rpow,mul_one] at h
  convert h using 1
  · unfold M;ring
  · congr 1;unfold M;ring

lemma weak_M (ha : a ∈ Ioo (0:ℝ) 1) (hx : 1 ≤ x) (ht : t ∈ Ioo (0:ℝ) 1) :
    M (x^t) a ≤ M x a ^ t := by
  rcases hx.eq_or_lt with he|he
  · simp [← he,M]
  exact (strict_M ha he ht).le

lemma M_one (ha : 0 ≤ a) (hx : 1 ≤ x) : 1 ≤ M x a :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx) ha)

lemma mix_pow (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s ≤ 1)
    (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Ioo (0:ℝ) 1) :
    1-r*σ (x^t)-s*σ (y^t) ≤ (1-r*σ x-s*σ y)^t := by
  have h := (Real.concaveOn_rpow ht.1.le ht.2.le).le_map_sum (t:=Finset.univ)
    (w:= ![1-r-s,r,s]) (p:= ![1,x⁻¹,y⁻¹])
    (by intro i _;fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_succ])
    (by intro i _;fin_cases i <;> simp <;> positivity)
  simp [Fin.sum_univ_succ,smul_eq_mul,Real.inv_rpow hx.le,Real.inv_rpow hy.le] at h
  unfold σ
  convert h using 1
  · ring
  · congr 1;ring

lemma shrink (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s ≤ 1) (hx : 1 < x) (hy : 1 ≤ y)
    (ht : t ∈ Ioo (0:ℝ) 1) (hf : J a b r s x y ≤ 1) :
    J a b r s (x^t) (y^t) < 1 := by
  have hx₀ := zero_lt_one.trans hx
  have hy₀ := zero_lt_one.trans_le hy
  have ha' := zero_lt_one.trans (M_gt hx ha.1)
  have hb' := zero_lt_one.trans_le (M_one hb.1.le hy)
  have hb'' := zero_lt_one.trans_le (M_one hb.1.le (Real.one_le_rpow hy ht.1.le))
  have hh := mul_lt_mul_of_pos_right (strict_M ha hx ht) hb''
  have hh' := hh.trans_le (mul_le_mul_of_nonneg_left (weak_M hb hy ht) (Real.rpow_pos_of_pos ha' t).le)
  have hm := mix hr hs hrs (Real.rpow_pos_of_pos hx₀ t) (Real.rpow_pos_of_pos hy₀ t)
  refine (mul_lt_mul_of_pos_right hh' hm).trans_le ?_
  rw [← Real.mul_rpow ha'.le hb'.le]
  refine (mul_le_mul_of_nonneg_left (mix_pow hr hs hrs hx₀ hy₀ ht) (by positivity)).trans ?_
  rw [← Real.mul_rpow (by positivity) (mix hr hs hrs hx₀ hy₀).le]
  exact Real.rpow_le_one (mul_pos (mul_pos ha' hb') (mix hr hs hrs hx₀ hy₀)).le hf ht.1.le


lemma sigma_mono (hy : 1 ≤ y) : σ y ∈ Ico (0:ℝ) 1 := by
  rcases hy.eq_or_lt with he|he
  · simp [← he,σ]
  exact ⟨(tilt he).1.le,(tilt he).2⟩

lemma face_le (ha : 0 < a) (hb : 0 < b) (hp : p ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) (hx : 1 ≤ x) (hy : 1 ≤ y) (he : 1-q*σ y ≤ x⁻¹) :
    J a b 0 q x y ≤ J a b (p*(1-q)) (q*(1-p)) x y := by
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (zero_le_one.trans (M_one ha.le hx))
    (zero_le_one.trans (M_one hb.le hy)))
  have hh : (1-q)*σ x ≤ q*σ y := by
    have h₀ : σ x ≤ q*σ y := by unfold σ; unfold σ at he;linarith
    exact (mul_le_of_le_one_left (sigma_mono hx).1 (sub_le_self _ hq.1)).trans h₀
  linarith only [mul_le_mul_of_nonneg_left hh hp.1]

lemma advance {z : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 1 < x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hzx : z ≤ x) (hf : 1 ≤ J a b r s x 1)
    (he : 1-r ≤ z*(1-r-s*σ y)) : J a b r s z y ≤ J a b r s x y := by
  have hx₀ := zero_lt_one.trans hx
  have hz₀ := zero_lt_one.trans_le hz
  have hid : (x-1)*(a*x*(1-r)-r*(1-a)) = x*(J a b r s x 1-1) := by
    simp [J,M,σ];field_simp;ring
  have hp := nonneg_of_mul_nonneg_right
    (hid.ge.trans' (mul_nonneg hx₀.le (sub_nonneg.mpr hf))) (sub_pos.mpr hx)
  have diff : (J a b r s x y-J a b r s z y)*(x*z) =
      M y b * (x-z) * (a*x*(z*(1-r-s*σ y))-r*(1-a)) := by
    unfold J M σ;field_simp;ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (mul_pos hx₀ hz₀)
  rw [diff]
  exact mul_nonneg (mul_nonneg (zero_le_one.trans (M_one hb.le hy)) (sub_nonneg.mpr hzx))
    (hp.trans (sub_le_sub (mul_le_mul_of_nonneg_left he (mul_pos ha hx₀).le) le_rfl))

lemma companion (ha : 0 < a) (hb : 0 < b) (hp : p ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) (hx : 1 < x) (hy : 1 ≤ y)
    (hf : 1 ≤ J a b (p*(1-q)) (q*(1-p)) x 1)
    (hi : J a b (p*(1-q)) (q*(1-p)) x y < 1) :
    ∃ z ∈ Icc 1 x, J a b (p*(1-q)) (q*(1-p)) z y < 1 ∧ J a b 0 q z y < 1 := by
  rcases le_or_gt (1-q*σ y) x⁻¹ with he|he
  · exact ⟨x,⟨hx.le,le_rfl⟩,hi,(face_le ha hb hp hq hx.le hy he).trans_lt hi⟩
  have hx₀ := zero_lt_one.trans hx
  have hd := (inv_pos.mpr hx₀).trans he
  have hz := (one_le_inv₀ hd).mpr (sub_le_self _ (mul_nonneg hq.1 (sigma_mono hy).1))
  have hzx := (inv_lt_comm₀ hd hx₀).mpr he
  have hi' := (advance ha hb hx hy hz hzx.le hf (by
    rw [← div_eq_inv_mul,le_div_iff₀ hd]
    nlinarith only [mul_nonneg (mul_nonneg hp.1 (sq_nonneg q)) (sigma_mono hy).1])).trans_lt hi
  exact ⟨_,⟨hz,hzx.le⟩,hi',(face_le ha hb hp hq hz hy (by simp)).trans_lt hi'⟩

lemma J_cont (a b r s : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ContinuousAt (fun z : ℝ × ℝ => J a b r s z.1 z.2) (x,y) := by
  unfold J M σ
  have h₁ : (x,y).1 ≠ 0 := hx.ne'
  have h₂ : (x,y).2 ≠ 0 := hy.ne'
  fun_prop (disch := assumption)

lemma separate (ha : 0 < a) (hb : 0 < b) (hp : p ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) (hx : 1 < x) (hn : ¬T a b p q x) :
    ∃ c, 1 ≤ c ∧ 1 < J a b p 0 x c ∧
      ∀ y ∈ Icc 1 c, 1 < J a b (p*(1-q)) (q*(1-p)) x y := by
  let f := J a b p 0 x
  let g := J a b (p*(1-q)) (q*(1-p)) x
  have hx₀ := zero_lt_one.trans hx
  have hp' := mul_pos (zero_lt_one.trans (M_gt hx ha))
    (mix hp.1 le_rfl (by simpa using hp.2) hx₀ zero_lt_one)
  let k := M x a * (1-p*σ x)
  have hk : 0 < k := by simpa [k] using hp'
  have hfid (y : ℝ) : f y = (1+(y-1)*b)*k := by unfold f J k M; ring
  have hf : StrictMono f := by
    intro u v huv
    rw [hfid,hfid]
    exact mul_lt_mul_of_pos_right (add_lt_add_right (mul_lt_mul_of_pos_right
      (show u-1 < v-1 by linarith) hb) _) hk
  rcases lt_or_ge 1 (f 1) with he|he
  · refine ⟨1,le_rfl,he,fun y hy => ?_⟩
    rw [le_antisymm hy.2 hy.1]
    have hh := mul_le_of_le_one_right (mul_nonneg hp.1 (tilt hx).1.le) (sub_le_self 1 hq.1)
    simp [f,J,M,σ] at he ⊢
    unfold σ at hh
    refine he.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ?_) ?_)
    · convert hh using 1; ring
    · exact zero_le_one.trans (M_gt hx ha).le
  let z := 1+(1/k-1)/b
  have hz : f z = 1 := by rw [hfid];unfold z;field_simp;ring
  have h₁ : 1 ≤ z := hf.le_iff_le.mp (he.trans_eq hz.symm)
  have hg (y : ℝ) (hy : y ∈ Icc 1 z) : 1 < g y := by
    by_contra! h
    exact hn ⟨y,hy.1,(hf.monotone hy.2).trans_eq hz,h⟩
  have hc : ContinuousAt g z :=
    (J_cont _ _ _ _ hx₀ (zero_lt_one.trans_le h₁)).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hh := hc.eventually (lt_mem_nhds (hg _ ⟨h₁,le_rfl⟩))
  obtain ⟨u,v,hz',huv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  obtain ⟨c,hzc,hcv⟩ := exists_between hz'.2
  refine ⟨c,h₁.trans hzc.le,hz.symm.trans_lt (hf hzc),?_⟩
  intro y hy
  rcases le_or_gt y z with he'|he'
  · exact hg y ⟨hy.1,he'⟩
  exact huv (show y ∈ Ioo u v from ⟨hz'.1.trans he',hy.2.trans_lt hcv⟩)

lemma margin {c : ℝ} (hx : 1 < x) (hc : 1 ≤ c)
    (hf : 1 < J a b p 0 x c) (hi : ∀ y ∈ Icc 1 c, 1 < J a b r s x y) :
    ∀ᶠ u in 𝓝 x, 1 < J a b p 0 u c ∧ ∀ y ∈ Icc 1 c, 1 < J a b r s u y := by
  have hx₀ := zero_lt_one.trans hx
  have h : ContinuousAt (fun u => J a b p 0 u c) x :=
    (J_cont a b p 0 hx₀ (zero_lt_one.trans_le hc)).comp (f:=fun u => (u,c)) (continuousAt_id.prodMk continuousAt_const)
  refine (h.eventually (lt_mem_nhds hf)).and (isCompact_Icc.eventually_forall_of_forall_eventually (P:=fun u y => 1 < J a b r s u y) ?_)
  intro y hy
  exact (J_cont a b r s hx₀ (zero_lt_one.trans_le hy.1)).eventually (lt_mem_nhds (hi y hy))

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
end
