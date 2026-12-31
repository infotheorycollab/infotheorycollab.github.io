import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.ArcControl

/-! Exact optimizer at a persistent-user crossing. A strict secant
inequality on the interior branch gives uniqueness. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
open Real Set Filter Topology Slot Slot.Inputs
variable {a b p q x y z E : ℝ}

def cross (E q : ℝ) := (1-q)/U E q

lemma cross_gt (h : 1 < E) (hq : q ∈ Ioo (0:ℝ) (cap E)) :
    1 < cross E q := by
  rw [cross,one_lt_div ((U_pos h).mpr hq.2)]
  unfold U
  linarith only [mul_pos hq.1 (tilt h).1]

lemma cross_eq (h : 1 < E) (hq : q ∈ Ioo (0:ℝ) (cap E)) :
    q*σ E = (1-q)*σ (cross E q) := by
  have hq' := sub_pos.mpr (hq.2.trans (cap_lt h))
  rw [show σ (cross E q) = 1-U E q/(1-q) by simp [σ,cross]]
  field_simp
  unfold U;ring

lemma before (h : 1 < E) (ha : a ∈ Ioo (0:ℝ) 1) (hq : 0 < q)
    (hp : q ≤ arc2P2B a E) :
    a*q*cross E q^2 < (1-a)*(1-q) := by
  have hc := hp.trans_lt (B_range h ha.1 ha.2).2
  have hs := tilt h
  have hv := (U_pos h).mpr hc
  have hq' := sub_pos.mpr (hc.trans (cap_lt h))
  have h₀ := zero_lt_one.trans h
  have he : 0 < 2*E-1-(E-1)*a := by nlinarith [ha.2]
  have h₁ : arc2Ustar a E ≤ U E q :=
    (U_B h).symm.trans_le (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hp (by linarith [hs.1])))
  have h₂ := pow_le_pow_left₀ (show 0 ≤ arc2Ustar a E by unfold arc2Ustar; positivity) h₁ 2
  unfold arc2Ustar at h₂
  rw [sq_sqrt (div_pos (mul_pos h₀ ha.1) he).le,div_le_iff₀ he] at h₂
  have h₃ : a*(1-U E q^2) ≤ (1+σ E)*(1-a)*U E q^2 := by
    apply le_of_mul_le_mul_left _ h₀
    unfold σ
    field_simp
    linarith only [h₂]
  have h₄ : (1+σ E)*q*(1-q) < 1-U E q^2 := by
    rw [show (1+σ E)*q = 1-U E q by unfold U;ring]
    have hh : U E q < 1 := by unfold U;exact sub_lt_self _ (mul_pos hq (by linarith [hs.1]))
    nlinarith [mul_pos (sub_pos.mpr hh) (add_pos hq hv)]
  have h₅ : a*q*(1-q) < (1-a)*U E q^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+σ E by linarith [hs.1])
    linarith only [h₃,mul_lt_mul_of_pos_left h₄ ha.1]
  unfold cross
  field_simp
  linarith only [h₅]

lemma match_face (h : 1 < E) (hq : q ∈ Ioo (0:ℝ) (cap E))
    (hd : M E b*arc2D q a E = 1) :
    J b a q 0 E (cross E q) = 1 ∧
    J b a 0 (1-q) E (cross E q) = 1 ∧ Crossing E b a q 1 := by
  have hc := cross_eq h hq
  have ht := tilt (cross_gt h hq)
  have hf : F E b a q (σ (cross E q)) = 1-σ (cross E q) := by
    rw [← D_id hc (hq.2.trans (cap_lt h)) ht.2,hd,one_mul]
  have hg := ((cross_identity (a:=b) (b:=a) hc).2 1).trans hf
  have hJ : J b a q 0 E (cross E q) = 1 := by
    have he : cross E q = 1+q*σ E/U E q := by
      have hh := (U_pos h).mpr hq.2
      unfold cross;field_simp;unfold U;ring
    change M E b*((1-q*σ E)*(1+q*σ E/U E q*a)) = 1 at hd
    unfold J M
    rw [he]
    unfold M at hd
    linarith only [hd]
  refine ⟨hJ,?_,_,⟨⟨ht.1.le,ht.2.le⟩,hf.le,hg.le⟩,hf,hg⟩
  simpa [J,hc] using hJ

lemma secant (ha : 0 < a) (hq : 0 < q) (hy : 1 ≤ y) (hz : y < z)
    (hs : a*q*z^2 < (1-a)*(1-q)) :
    M z a*(1-(1-q)*σ z) < M y a*(1-(1-q)*σ y) := by
  have hy₀ := zero_lt_one.trans_le hy
  have hz₀ := hy₀.trans hz
  have h₁ : a*q*y*z < (1-a)*(1-q) := by
    refine lt_trans ?_ hs
    rw [sq,← mul_assoc]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hz (mul_pos ha hq)) hz₀
  apply lt_of_mul_lt_mul_right _ (mul_pos hy₀ hz₀).le
  unfold M σ
  field_simp
  linarith only [mul_pos (sub_pos.mpr hz) (sub_pos.mpr h₁)]


lemma persist_opt (h : 1 < E) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hq : 0 < q) (hp : q ≤ arc2P2B a E) (hd : M E b*arc2D q a E = 1) :
    Crossing E b a q 1 ∧
      IsGreatest {x : ℝ | 1 < x ∧ T b a q 1 x} E := by
  have hc : q ∈ Ioo (0:ℝ) (cap E) := ⟨hq,hp.trans_lt (B_range h ha.1 ha.2).2⟩
  have hq' := hc.2.trans (cap_lt h)
  obtain ⟨hf,hi,hC⟩ := match_face h hc hd
  have hy := cross_gt h hc
  refine ⟨hC,⟨h,cross E q,hy.le,hf.le,by simpa using hi.le⟩,?_⟩
  rintro x ⟨hx,w,hw,hf',hi'⟩
  by_contra! hh
  let t := log E/log x
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨div_pos (log_pos h) (log_pos hx),
    (div_lt_one (log_pos hx)).mpr (log_lt_log (zero_lt_one.trans h) hh)⟩
  have hid : x^t = E := by
    rw [rpow_def_of_pos (zero_lt_one.trans hx)]
    unfold t
    rw [mul_div_cancel₀ _ (log_pos hx).ne',exp_log (zero_lt_one.trans h)]
  let y := w^t
  have hy' : 1 ≤ y := one_le_rpow hw ht.1.le
  have h₁ := shrink hb ha hq.le le_rfl (by linarith : q+(0:ℝ) ≤ 1) hx hw ht hf'
  have h₂ := shrink hb ha (r:=0) le_rfl (sub_nonneg.mpr hq'.le) (by linarith) hx hw ht
    (by simpa using hi')
  rw [hid] at h₁ h₂
  have hv := zero_lt_one.trans (M_gt h hb.1)
  rcases lt_or_ge y (cross E q) with he|he
  · have hs := secant ha.1 hq hy' he (before h ha hq hp)
    have hz := mul_lt_mul_of_pos_left hs hv
    simp only [J,zero_mul,sub_zero,mul_assoc] at hi h₂
    rw [hi] at hz
    exact hz.not_ge h₂.le
  have hs : M (cross E q) a ≤ M y a := by unfold M;nlinarith [ha.1]
  have hm := sub_pos.mpr ((mul_le_of_le_one_left (tilt h).1.le hq'.le).trans_lt (tilt h).2)
  have hz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hv.le) hm.le
  simp only [J,zero_mul,sub_zero] at hf h₁
  rw [hf] at hz
  exact hz.not_gt h₁


def β (E a q : ℝ) := 1/(E-1)*(1/arc2D q a E-1)

lemma beta_range (h : 1 < E) (ha : a ∈ Ioo (0:ℝ) 1) (hq : 0 < q)
    (hp : q ≤ arc2P2B a E) :
    β E a q ∈ Ioo (0:ℝ) 1 ∧ M E (β E a q)*arc2D q a E = 1 := by
  have hc := hp.trans_lt (B_range h ha.1 ha.2).2
  have hu := (U_pos h).mpr hc
  have hs := tilt h
  have hd := D_pos h ha.1 ⟨hq,hc⟩
  have hD : arc2D q a E < 1 := by simpa [arc2D] using D_anti h ha.1 ha.2 hq hp
  have hq' := hc.trans (cap_lt h)
  have he : E⁻¹ < arc2D q a E := by
    refine lt_trans (b:=1-q*σ E) ?_ ?_
    · have := mul_lt_of_lt_one_left hs.1 hq'
      unfold σ at this ⊢
      linarith
    have hf := mul_lt_of_lt_one_left hs.1 hq'
    exact lt_mul_of_one_lt_right (sub_pos.mpr (hf.trans hs.2))
      (lt_add_of_pos_right _ (mul_pos (div_pos (mul_pos hq hs.1) hu) ha.1))
  have h₀ := sub_pos.mpr h
  have hx₀ := zero_lt_one.trans h
  unfold β M
  refine ⟨⟨mul_pos (one_div_pos.mpr h₀) (sub_pos.mpr ((one_lt_div hd).mpr hD)),?_⟩,?_⟩
  · rw [one_div,inv_mul_lt_iff₀ h₀,mul_one,sub_lt_sub_iff_right]
    rw [one_div]
    exact (inv_lt_comm₀ hd hx₀).mpr he
  field_simp
  ring

def sat (a q : ℝ) := (1-q)*(1-a)/(a*q)

lemma saturation_iff (h : 1 < E) (ha : 0 < a) (hq : 0 < q) :
    E ≤ sat a q ↔ q ≤ arc1P2Star a E := by
  rw [sat,le_div_iff₀ (mul_pos ha hq),arc1P2Star,le_div_iff₀ (show 0 < 1+(E-1)*a from zero_lt_one.trans (M_gt h ha))]
  constructor <;> intro hh <;> linarith

lemma first_opt (h : 1 < E) (ha : 0 < a) (hb : 0 < b) (hq : 0 < q)
    (hs : q ≤ arc1P2Star a E) :
    IsGreatest {x : ℝ | 1 < x ∧ T a b 1 q x} (sat a q) := by
  have hr := h.trans_le ((saturation_iff h ha hq).mpr hs)
  have he := (saturation hr ha).mpr ((saturation_iff hr ha hq).mp le_rfl)
  refine ⟨⟨hr,1,le_rfl,?_,?_⟩,?_⟩
  · have hm := mul_le_of_le_one_left (tilt hr).1.le (sub_le_self 1 hq.le)
    have ht := (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hm)
      (zero_lt_one.trans (M_gt hr ha)).le).trans he
    simpa [J,σ,M] using ht
  · simpa [J,M] using he
  rintro x ⟨hx,y,hy,_,hi⟩
  apply (saturation_iff hx ha hq).mpr
  apply (saturation hx ha).mp
  simp only [J,one_mul,sub_self,mul_zero,zero_mul,sub_zero] at hi
  have hm := zero_lt_one.trans (M_gt hx ha)
  have hc := sub_pos.mpr ((mul_le_of_le_one_left (tilt hx).1.le
    (sub_le_self _ hq.le)).trans_lt (tilt hx).2)
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hm.le (M_one hb.le hy)) hc.le).trans hi

def frontier (E a b q : ℝ) :=
  b ∈ Ioo (0:ℝ) 1 ∧ Crossing E b a q 1 ∧
  ∃ H : Inputs a b 1 q, Nonempty (Law a b 1 q) ∧
    ∀ L : Law a b 1 q,
      Tendsto (Rows.exponent (H.kernel L) Prod.fst) atTop (𝓝 (log (sat a q))) ∧
      Tendsto (Rows.exponent (H.kernel L) Prod.snd) atTop (𝓝 (log E))

lemma boundary (h : 1 < E) (ha : a ∈ Ioo (0:ℝ) 1) (hq : 0 < q)
    (hp : q ≤ arc2P2B a E) (hs : q ≤ arc1P2Star a E) :
    frontier E a (β E a q) q := by
  obtain ⟨hb,he⟩ := beta_range h ha hq hp
  have hc := hp.trans_lt (B_range h ha.1 ha.2).2
  obtain ⟨hC,hm⟩ := persist_opt h ha hb hq hp he
  have hi := first_opt h ha.1 hb.1 hq hs
  let H : Inputs a (β E a q) 1 q :=
    ⟨ha,hb,⟨zero_lt_one,le_rfl⟩,hq,(hc.trans (cap_lt h)).le⟩
  have ho := persistent h ha.1 hb.1 ⟨hq,hc⟩ he.le hs
  exact ⟨hb,hC,H,H.existence h ((cast_T h ha.1 hb.1 ho.1).mpr ho.2.2.1) hm.1.2,
    fun L => ⟨(H.left L).exact_at hi,(H.right L).exact_at hm⟩⟩

theorem arc1_opt (h : 2 < E) (hj : lam1Join E ≤ a) (ha' : a < 1) :
    frontier E a (arc1Lam2 a E) (arc1P2Star a E) ∧
    sat a (arc1P2Star a E) = E := by
  have hE : 1 < E := by linarith
  have ha := (joinRootV_props h).2.2.2.2.1.trans_le hj
  have hm := zero_lt_one.trans (M_gt hE ha)
  have hs := sub_pos.mpr ha'
  refine ⟨boundary hE ⟨ha,ha'⟩ (div_pos hs hm) (lem1_arc1_closure h hj ha').1 le_rfl,?_⟩
  change (1-(1-a)/M E a)*(1-a)/(a*((1-a)/M E a)) = E
  field_simp
  unfold M;ring

theorem arc2_opt (h : 1 < E) (ha : a ∈ Ioo (0:ℝ) 1)
    (hs : E ≤ x1SatClosed (arc2Ustar a E) E) :
    frontier E a (arc2Lam2 a E) (arc2P2B a E) ∧
    sat a (arc2P2B a E) = x1SatClosed (arc2Ustar a E) E := by
  have he := (thm6_arc2_amgm h ha.1 ha.2).2.2.2.2.1
  have hq := B_range h ha.1 ha.2
  have hid : arc2Lam2 a E = β E a (arc2P2B a E) := by
    apply le_antisymm
    · exact (bound_iff h ha.1 hq).mp ((B_id h ha.1 ha.2).mpr le_rfl)
    exact (B_id h ha.1 ha.2).mp ((bound_iff h ha.1 hq).mpr le_rfl)
  rw [hid]
  exact ⟨boundary h ha hq.1 le_rfl ((saturation_iff h ha.1 hq.1).mp (hs.trans_eq he.symm)),he⟩

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
end
