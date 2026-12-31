import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.DegenerateRight

/-! Radial monotonicity for the two simultaneous tests. On a ray where
α(1-1/x)=β(1-1/y)=t the common residual divided by t is strictly increasing. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Taper
open Real Filter Topology Set
variable {A B : ArrivalLaw} {x y z t u μ ν a b : ℝ}

def D (a x : ℝ) := a*(1-x⁻¹)
def X (a t : ℝ) := (1-t/a)⁻¹
def J (A : ArrivalLaw) (a x : ℝ) := A.mgf x * success a x
def H₁ (A B : ArrivalLaw) (a x y : ℝ) := A.mgf x*B.mgf y*success a x
def H₂ (A B : ArrivalLaw) (a x y : ℝ) := A.mgf x*B.mgf y*success a y
def R (A B : ArrivalLaw) (a b x y : ℝ) :=
  A.score a x/a + A.mgf x*(B.score b y/b)

lemma success_eq (a x : ℝ) : success a x = 1-D a x := by unfold D success; ring

lemma D_range (ha : 0 < a) (hx : 1 < x) : D a x ∈ Ioo 0 a := by
  have hx₀ := zero_lt_one.trans hx
  exact ⟨mul_pos ha (sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)),
    mul_lt_of_lt_one_right ha (sub_lt_self _ (inv_pos.mpr hx₀))⟩
lemma D_X (ha : 0 < a) (t : ℝ) : D a (X a t) = t := by
  unfold D X; rw [inv_inv,sub_sub_cancel,mul_div_cancel₀ _ ha.ne']
lemma X_D (ha : 0 < a) (x : ℝ) : X a (D a x) = x := by
  unfold D X; rw [mul_div_cancel_left₀ _ ha.ne',sub_sub_cancel,inv_inv]
lemma X_mono (ha : 0 < a) (ht : t < u) (hu : u < a) : X a t < X a u :=
  inv_strictAnti₀ (sub_pos.mpr ((div_lt_one ha).mpr hu))
    (sub_lt_sub_left ((div_lt_div_iff_of_pos_right ha).mpr ht) _)
lemma X_gt (ha : 0 < a) (ht : t ∈ Ioo 0 a) : 1 < X a t := by
  simpa [X] using X_mono ha ht.1 ht.2
lemma X_lt (ha : 0 < a) (hx : 1 < x) (ht : t < D a x) : X a t < x :=
  (X_mono ha ht (D_range ha hx).2).trans_eq (X_D ha x)
lemma X_cont (ha : 0 < a) (ht : t < a) : ContinuousAt (X a) t :=
  (continuousAt_const.sub (continuousAt_id.div_const _)).inv₀
    (sub_pos.mpr ((div_lt_one ha).mpr ht)).ne'

lemma score_id (ha : 0 < a) (hx : 1 < x) (hr : ↑x < A.radius) :
    D a x * (A.score a x/a) = (A.mgf x-1) * success a x := by
  have he := A.slope_mul hx.le hr
  rw [← he]
  have hx₀ := zero_lt_one.trans hx
  unfold D ArrivalLaw.score success
  field_simp

lemma residual (ha : 0 < a) (hb : 0 < b) (hx : 1 < x) (hr : ↑x < A.radius)
    (hy : 1 < y) (hs : ↑y < B.radius) (he : D a x = D b y) :
    H₁ A B a x y - 1 = D a x*(R A B a b x y-1) := by
  have h₁ := score_id ha hx hr
  have h₂ := score_id hb hy hs
  rw [← he] at h₂
  rw [success_eq] at h₁ h₂
  rw [← he] at h₂
  unfold R H₁
  rw [success_eq]
  linear_combination -h₁ - A.mgf x*h₂

lemma score_nondec (ha : a ∈ Ioc (0:ℝ) 1) (hx : 1 ≤ x) (hxz : x ≤ z) (hr : ↑z < A.radius) :
    0 < A.score a x ∧ A.score a x ≤ A.score a z := by
  have hs := A.slope_mono hx hxz hr
  have h₀ := A.slope_mono le_rfl hx ((WithTop.coe_le_coe.mpr hxz).trans_lt hr)
  rw [A.slope_one] at h₀
  have hp := A.mean_pos.trans_le h₀
  have ht := sub_nonneg.mpr ha.2
  have hq := add_pos_of_nonneg_of_pos (mul_nonneg (zero_le_one.trans hx) ht) ha.1
  exact ⟨mul_pos hp hq,mul_le_mul hs (add_le_add_left
    (mul_le_mul_of_nonneg_right hxz ht) _) hq.le (hp.le.trans hs)⟩

lemma radial_strict {w : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (hx : 1 ≤ x) (hxz : x < z) (hr : ↑z < A.radius)
    (hy : 1 ≤ y) (hyw : y ≤ w) (hs : ↑w < B.radius) :
    R A B a b x y < R A B a b z w := by
  have h₁ := score_nondec ha hx hxz.le hr
  have h₂ := score_nondec hb hy hyw hs
  have h₃ := A.mgf_strictMono (zero_lt_one.trans_le hx) hxz hr
  have h₄ := A.mgf_pos (zero_lt_one.trans (hx.trans_lt hxz)) hr
  exact add_lt_add_of_le_of_lt (div_le_div_of_nonneg_right h₁.2 ha.1.le)
    ((mul_lt_mul_of_pos_right h₃ (div_pos h₂.1 hb.1)).trans_le
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₂.2 hb.1.le) h₄.le))

lemma H_eq (A B : ArrivalLaw) (he : D a x = D b y) : H₁ A B a x y = H₂ A B b x y := by
  unfold H₁ H₂; rw [success_eq,success_eq,he]

lemma ray_scale (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (hx : 1 < x) (hr : ↑x < A.radius) (hy : 1 < y) (hs : ↑y < B.radius)
    (he : D a x = D b y) (hh : H₁ A B a x y ≤ 1) (ht : t ∈ Ioo 0 (D a x)) :
    1 < X a t ∧ X a t < x ∧ 1 < X b t ∧ X b t < y ∧
      H₁ A B a (X a t) (X b t) < 1 ∧ H₂ A B b (X a t) (X b t) < 1 := by
  have h₁ := D_range ha.1 hx
  have h₂ := D_range hb.1 hy
  have ht' := ht.2.trans_eq he
  have hx' := X_gt ha.1 ⟨ht.1,ht.2.trans h₁.2⟩
  have hy' := X_gt hb.1 ⟨ht.1,ht'.trans h₂.2⟩
  have hxt := X_lt ha.1 hx ht.2
  have hyt := X_lt hb.1 hy ht'
  have hu := residual ha.1 hb.1 hx hr hy hs he
  have hm : R A B a b x y ≤ 1 := by
    by_contra! h
    linarith [mul_pos h₁.1 (sub_pos.mpr h)]
  have hl := (radial_strict ha hb hx'.le hxt hr hy'.le hyt.le hs).trans_le hm
  have he' := (D_X ha.1 t).trans (D_X hb.1 t).symm
  have hh' := residual ha.1 hb.1 hx' ((WithTop.coe_lt_coe.mpr hxt).trans hr)
    hy' ((WithTop.coe_lt_coe.mpr hyt).trans hs) he'
  rw [D_X ha.1] at hh'
  have hg := sub_neg.mp (hh'.trans_lt (mul_neg_of_pos_of_neg ht.1 (sub_neg.mpr hl)))
  exact ⟨hx',hxt,hy',hyt,hg,(H_eq A B he').symm.trans_lt hg⟩

lemma radial (ha : 0 < μ) (hb : 0 < ν)
    (hx : 1 < x) (hr : ↑x < A.radius) (hy : 1 < y) (hs : ↑y < B.radius)
    (h₁ : H₁ A B μ x y ≤ 1) (h₂ : H₂ A B ν x y ≤ 1)
    (hμ : μ ≤ 1) (hν : ν ≤ 1) (hz : z ∈ Ioo 1 y) :
    ∃ w : ℝ, 1 < w ∧ ↑w < A.radius ∧ H₁ A B μ w z < 1 ∧ H₂ A B ν w z < 1 := by
  let m := min (D μ x) (D ν y)
  have hp : 0 < m := lt_min (D_range ha hx).1 (D_range hb hy).1
  let a := m/(1-x⁻¹)
  let b := m/(1-y⁻¹)
  have hu := sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)
  have hv := sub_pos.mpr (inv_lt_one_of_one_lt₀ hy)
  have hax : a ≤ μ := (div_le_iff₀ hu).mpr (min_le_left _ _)
  have hby : b ≤ ν := (div_le_iff₀ hv).mpr (min_le_right _ _)
  have ha' : a ∈ Ioc (0:ℝ) 1 := ⟨div_pos hp hu,hax.trans hμ⟩
  have hb' : b ∈ Ioc (0:ℝ) 1 := ⟨div_pos hp hv,hby.trans hν⟩
  have he : D a x = m := div_mul_cancel₀ _ hu.ne'
  have he' : D b y = m := div_mul_cancel₀ _ hv.ne'
  have hh : H₁ A B a x y ≤ 1 := by
    unfold H₁ H₂ at *
    rw [success_eq,he]
    rcases min_choice (D μ x) (D ν y) with h|h
    · rw [show m = D μ x from h,← success_eq]; exact h₁
    rw [show m = D ν y from h,← success_eq]; exact h₂
  have ht := D_range hb'.1 hz.1
  have ht' : D b z < D a x := by
    rw [he,← he']
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left
      (inv_strictAnti₀ (zero_lt_one.trans hz.1) hz.2) _) hb'.1
  obtain ⟨h,hw,_,_,hi,hf⟩ := ray_scale ha' hb' hx hr hy hs (he.trans he'.symm) hh
    (show D b z ∈ Ioo 0 (D a x) from ⟨ht.1,ht'⟩)
  rw [X_D hb'.1] at hi hf
  have hr' := (WithTop.coe_lt_coe.mpr hw).trans hr
  have hw' := mul_pos (A.mgf_pos (zero_lt_one.trans h) hr') (B.mgf_pos (zero_lt_one.trans hz.1)
    ((WithTop.coe_lt_coe.mpr hz.2).trans hs))
  refine ⟨_,h,hr',lt_of_le_of_lt ?_ hi,lt_of_le_of_lt ?_ hf⟩
  · unfold H₁; rw [success_eq,success_eq]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_right hax
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ h)).le) _) hw'.le
  unfold H₂; rw [success_eq,success_eq]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_right hby
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hz.1)).le) _) hw'.le

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Taper
end

/-! Squeeze the actual second marginal at the constrained optimizer. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
open Real Set Filter Topology Taper

lemma ArrivalLaw.room (B : ArrivalLaw) {y b : ℝ} (hr : ↑y < B.radius) (hb : y < b) :
    ∃ z ∈ Ioo y b, ↑z < B.radius := by
  cases h : B.radius with
  | top =>
    obtain ⟨z,hz⟩ := exists_between hb
    exact ⟨z,hz,WithTop.coe_lt_top _⟩
  | coe R =>
    rw [h,WithTop.coe_lt_coe] at hr
    obtain ⟨z,hz,hz'⟩ := exists_between (lt_min hb hr)
    exact ⟨z,⟨hz,(lt_min_iff.mp hz').1⟩,WithTop.coe_lt_coe.mpr (lt_min_iff.mp hz').2⟩

namespace StationaryQueues
variable {A B : ArrivalLaw} {C : TwoUserMprChannel} {p q x y : ℝ}
    (L : StationaryQueues A B C p q) (h₁ : 0 < C.mu1 p q)
    (h₂ : C.mu2 p q = 0) (h₃ : C.mu12 p q = 0)
include L h₁ h₂ h₃

lemma tail2_pos (n : ℕ) : 0 < L.tail2 n := by
  let P := L.stationaryKernel h₁ h₂ h₃
  obtain ⟨s,hs,_,hn⟩ := L.large_right h₁ h₂ h₃ n
  have ht := (P.tail_sum n Prod.snd).summable.le_tsum s (fun u _ => by split <;> simp [P.nonneg])
  rw [(P.tail_sum n Prod.snd).tsum_eq,ite_eq_left hn] at ht
  exact hs.trans_le ht

theorem right_rate (hν : 0 < C.nu2 q) (ha : A.IsSteep)
    (hg : IsGreatest (feasible A B (C.mu1 p q) (C.nu2 q)) y) :
    Tendsto (fun n : ℕ => -((n:ℝ)⁻¹ * log (L.tail2 n))) atTop (𝓝 (log y)) := by
  obtain ⟨hy,hr,x,hx,hxr,hi,hf⟩ := hg.1
  have hx' := hx.lt_of_ne (by
    intro he
    rw [← he,A.mgf_one,show success (C.mu1 p q) 1 = 1 by simp [success],one_mul,mul_one] at hi
    exact (B.mgf_gt_one hy hr).not_ge hi)
  have hm := L.left_service h₁ 0
  have hμ := hm.2.1.trans hm.2.2
  have hν' := nu2_le L.hp2 C
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have he := (lt_log_iff_exp_lt (zero_lt_one.trans hy)).mp hb
    obtain ⟨z,hz,hz'⟩ := exists_between (max_lt hy he)
    have hz₀ := (le_max_left _ _).trans_lt hz
    have hzb := (lt_log_iff_exp_lt (zero_lt_one.trans hz₀)).mpr ((le_max_right _ _).trans_lt hz)
    obtain ⟨w,hw,hwr,hw₁,hw₂⟩ := radial h₁ hν hx' hxr hy hr hi hf hμ hν'
      (show z ∈ Ioo 1 y from ⟨hz₀,hz'⟩)
    obtain ⟨M,hM,hbound⟩ := L.second_upper h₁ h₂ h₃ hw.le hwr hz₀
      ((WithTop.coe_lt_coe.mpr hz').trans hr) hw₁ hw₂
    have hh := L.tail2_pos h₁ h₂ h₃
    have ht := fosterLyapunovTailBound_proved 2 L.tail2 z hh
      ⟨1,M,one_pos,hM,fun n => ⟨(hh n).le,by simpa using hbound n⟩⟩ hz₀
      ((log z-b)/2) (by linarith)
    filter_upwards [ht] with n hn
    linarith
  intro b hb
  have he := (log_lt_iff_lt_exp (zero_lt_one.trans hy)).mp hb
  obtain ⟨z,⟨hz,hz'⟩,hzr⟩ := B.room hr he
  have hz₀ := hy.trans hz
  have hzb := (log_lt_iff_lt_exp (zero_lt_one.trans hz₀)).mpr hz'
  obtain ⟨c,hc,hcr,hg₁,hg₂⟩ := separate A B ha ⟨hν.le,hν'⟩ hz₀ hzr
    (fun h => hz.not_ge (hg.2 h))
  have ht := L.second_lower h₁ h₂ h₃ hc hcr hz₀ hzr hg₁ hg₂
  let P := L.stationaryKernel h₁ h₂ h₃
  have hh := P.upper_rate (Q:=Prod.snd) hz₀ ht ((b-log z)/2) (by linarith)
  filter_upwards [hh] with n hn
  exact hn.trans_lt (by linarith)

end StationaryQueues
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
