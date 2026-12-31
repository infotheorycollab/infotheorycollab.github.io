import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.CeffThreeArc
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Asymptotics.Defs
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.LqfHierarchy

/-! Collision descent. A compact minimization replaces following a path to
first exit. In the rival coordinate t = 1 - 1/y we clear denominators by
1 - t. The extra endpoint t = 1 is infeasible when both rates are positive. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
open Set Real Filter Topology
variable {E a b p q t u : ℝ}

def σ (E : ℝ) := 1 - E⁻¹
def M (E a : ℝ) := 1 + (E-1)*a
def W (E a b t : ℝ) := M E a * (1-t+b*t)
def F (E a b p t : ℝ) := W E a b t * (1-p*σ E)
def G (E a b p q t : ℝ) := W E a b t * (1-p*(1-q)*σ E-q*(1-p)*t)

def Test (E a b p q t : ℝ) :=
  t ∈ Icc (0:ℝ) 1 ∧ F E a b p t ≤ 1-t ∧ G E a b p q t ≤ 1-t

def OK (E a b p q : ℝ) :=
  p ∈ Icc (0:ℝ) 1 ∧ q ∈ Icc (0:ℝ) 1 ∧ (∃ t, Test E a b p q t) ∧ ∃ u, Test E b a q p u

lemma tilt (h : 1 < E) : 0 < σ E ∧ σ E < 1 :=
  ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ h),sub_lt_self _ (inv_pos.mpr (by linarith))⟩
lemma M_gt (h : 1 < E) (ha : 0 < a) : 1 < M E a :=
  lt_add_of_pos_right _ (mul_pos (by linarith) ha)
lemma weight (h : 1 < E) (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1) :
    1-t < W E a b t := by
  have hm := M_gt h ha
  unfold W
  rcases ht.1.eq_or_lt with h₀|h₀
  · rw [← h₀]; simpa using hm
  nlinarith [mul_pos (zero_lt_one.trans hm) (mul_pos hb h₀),
    mul_nonneg (sub_nonneg.mpr hm.le) (sub_nonneg.mpr ht.2)]

lemma endpoint (h : 1 < E) (ha : 0 < a) (hb : 0 < b) (hp : p ∈ Icc (0:ℝ) 1)
    (hf : Test E a b p q t) : 0 < p ∧ t < 1 := by
  have hw := weight h ha hb hf.1
  have hw' := (sub_nonneg.mpr hf.1.2).trans_lt hw
  have hφ := hf.2.1
  unfold F at hφ
  constructor
  · by_contra! hn
    rw [le_antisymm hn hp.1,zero_mul,sub_zero,mul_one] at hφ
    exact hw.not_ge hφ
  have hs : p*σ E < 1 := (mul_le_of_le_one_left (tilt h).1.le hp.2).trans_lt (tilt h).2
  exact sub_pos.mp ((mul_pos hw' (sub_pos.mpr hs)).trans_le hφ)

lemma coordinate (h : 1 < E) (ha : 0 < a) (hb : 0 < b) (hp : p ∈ Icc (0:ℝ) 1) :
    (∃ t, Test E a b p q t) ↔ ∃ y : ℝ, 1 ≤ y ∧
      M E a * M y b * (1-p*σ E) ≤ 1 ∧
      M E a * M y b * (1-p*(1-q)*σ E-q*(1-p)*σ y) ≤ 1 := by
  have he (y : ℝ) (hy : 0 < y) : Test E a b p q (σ y) ↔
      σ y ∈ Icc (0:ℝ) 1 ∧ M E a * M y b * (1-p*σ E) ≤ 1 ∧
      M E a * M y b * (1-p*(1-q)*σ E-q*(1-p)*σ y) ≤ 1 := by
    have hw : W E a b (σ y) = (M E a * M y b)*y⁻¹ := by
      unfold W M σ; field_simp; ring
    unfold Test F G
    rw [hw, show 1-σ y = y⁻¹ by simp [σ],mul_right_comm _ y⁻¹,mul_right_comm _ y⁻¹,
      mul_le_iff_le_one_left (inv_pos.mpr hy),mul_le_iff_le_one_left (inv_pos.mpr hy)]
  constructor
  · rintro ⟨t,hf⟩
    have ht := (endpoint h ha hb hp hf).2
    have hy := inv_pos.mpr (sub_pos.mpr ht)
    have he' := he _ hy
    have hid : σ ((1-t)⁻¹) = t := by simp [σ]
    rw [hid] at he'
    exact ⟨_,(one_le_inv₀ (sub_pos.mpr ht)).mpr (sub_le_self _ hf.1.1), by rw [hid]; exact (he'.mp hf).2⟩
  rintro ⟨y,hy,hf⟩
  have hy' := zero_lt_one.trans_le hy
  exact ⟨_,(he y hy').mpr ⟨⟨sub_nonneg.mpr ((inv_le_one₀ hy').mpr hy),
    sub_le_self _ (inv_pos.mpr hy').le⟩,hf⟩⟩

theorem minimize (h : ∃ p q, OK E a b p q) :
    ∃ p q, OK E a b p q ∧ ∀ r s, OK E a b r s → p+q ≤ r+s := by
  let C := Icc (0:ℝ) 1
  let T := (C ×ˢ C) ×ˢ (C ×ˢ C)
  let H := {z : (ℝ × ℝ) × (ℝ × ℝ) |
      (F E a b z.1.1 z.2.1 ≤ 1-z.2.1 ∧ G E a b z.1.1 z.1.2 z.2.1 ≤ 1-z.2.1) ∧
      (F E b a z.1.2 z.2.2 ≤ 1-z.2.2 ∧ G E b a z.1.2 z.1.1 z.2.2 ≤ 1-z.2.2)}
  have hc : IsCompact C := isCompact_Icc
  have hH : IsClosed H := by
    unfold H F G W
    simp only [Set.ofPred_and]
    apply IsClosed.inter <;> apply IsClosed.inter <;> apply isClosed_le <;> fun_prop
  have hT : IsCompact (T ∩ H) :=
    ((hc.prod hc).prod (hc.prod hc)).inter_right hH
  have lift (r s : ℝ) (hr : OK E a b r s) : ∃ w, ((r,s),w) ∈ T ∩ H := by
    obtain ⟨hr,hs,⟨t,ht,h₁⟩,⟨u,hu,h₂⟩⟩ := hr
    exact ⟨(t,u),⟨⟨hr,hs⟩,ht,hu⟩,h₁,h₂⟩
  obtain ⟨p,q,hpq⟩ := h
  obtain ⟨w,hw⟩ := lift p q hpq
  obtain ⟨⟨⟨r,s⟩,t,u⟩,⟨⟨⟨hr,hs⟩,ht,hu⟩,h₁,h₂⟩,hmin⟩ :=
    hT.exists_isMinOn (f := fun z => z.1.1 + z.1.2) ⟨_,hw⟩ (by fun_prop)
  refine ⟨r,s,⟨hr,hs,⟨t,ht,h₁⟩,u,hu,h₂⟩,?_⟩
  intro i j hij
  obtain ⟨v,hv⟩ := lift i j hij
  exact hmin hv

lemma mono (h : 1 < E) (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc (0:ℝ) 1)
    {r s : ℝ} (h₁ : p*(1-q) ≤ r*(1-s)) (h₂ : q*(1-p) ≤ s*(1-r)) :
    G E a b r s t ≤ G E a b p q t := by
  have hw := (sub_nonneg.mpr ht.2).trans (weight h ha hb ht).le
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (sub_le_sub_left (mul_le_mul_of_nonneg_right h₁ (tilt h).1.le) 1)
    (mul_le_mul_of_nonneg_right h₂ ht.1)) hw

lemma dominate (h : 1 < E) (ha : 0 < a) (hb : 0 < b)
    {r s : ℝ} (hp : p ≤ r) (h₁ : p*(1-q) ≤ r*(1-s)) (h₂ : q*(1-p) ≤ s*(1-r))
    (hf : Test E a b p q t) : Test E a b r s t := by
  have hw := (sub_nonneg.mpr hf.1.2).trans (weight h ha hb hf.1).le
  exact ⟨hf.1,(mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hp (tilt h).1.le) 1) hw).trans hf.2.1,
    (mono h ha hb hf.1 h₁ h₂).trans hf.2.2⟩

lemma project (h : 1 < E) (ha : 0 < a) (hb : 0 < b)
    (hf : OK E a b p q) (hs : p+q ≤ 1) :
    ∃ r ∈ Ioo (0:ℝ) 1, OK E a b r (1-r) := by
  obtain ⟨hp,hq,⟨t,ht⟩,u,hu⟩ := hf
  obtain ⟨hr,hr',h₁,h₂⟩ := thm6_sum_le_one_reduction hp.1 hq.1 hs
  let r := √(p*(1-q))
  have hr₀ : 0 < r := (endpoint h ha hb hp ht).1.trans_le hr
  have hq₀ := (endpoint h hb ha hq hu).1
  have hr₁ : r < 1 := hr'.trans_lt (sub_lt_self _ hq₀)
  have hpr : p*(1-q) ≤ r*(1-(1-r)) := by rw [sub_sub_cancel,← sq]; exact h₁
  have hqr : q*(1-p) ≤ (1-r)*(1-r) := by rw [← sq]; exact h₂
  refine ⟨r,⟨hr₀,hr₁⟩,⟨hr₀.le,hr₁.le⟩,⟨by linarith,by linarith⟩,
    ⟨t,dominate h ha hb hr hpr hqr ht⟩,u,dominate h hb ha ?_ hqr hpr hu⟩
  change r ≤ 1-q at hr'
  linarith

def Crossing (E a b p q : ℝ) :=
  ∃ t, Test E a b p q t ∧ F E a b p t = 1-t ∧ G E a b p q t = 1-t

lemma improve (h : 1 < E) (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (_hs : 1 < p+q)
    (hf : Test E a b p q t) (hn : ¬Crossing E a b p q) :
    ∃ v, Test E a b p q v ∧ F E a b p v < 1-v := by
  rcases hf.2.1.eq_or_lt with he|hlt
  · have hg := hf.2.2.lt_of_ne (fun h' => hn ⟨t,hf,he,h'⟩)
    have hw := (sub_nonneg.mpr hf.1.2).trans_lt (weight h ha hb hf.1)
    have ht : 0 < t := by
      by_contra! hh
      have ht' := le_antisymm hh hf.1.1
      unfold F at he
      unfold G at hg
      rw [ht'] at he hg hw
      have hd : 1-p*σ E ≤ 1-p*(1-q)*σ E-q*(1-p)*0 := by
        nlinarith [mul_nonneg (mul_nonneg hp.1 hq.1) (tilt h).1.le]
      exact hg.not_ge (he.symm.trans_le (mul_le_mul_of_nonneg_left hd hw.le))
    have hc : ContinuousAt (fun v => G E a b p q v - (1-v)) t := by
      unfold G W; fun_prop
    have hh : ∀ᶠ v in 𝓝[<] t, G E a b p q v - (1-v) < 0 :=
      (hc.eventually (gt_mem_nhds (sub_neg.mpr hg))).filter_mono nhdsWithin_le_nhds
    have hh' : ∀ᶠ v in 𝓝[<] t, 0 < v := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)
    obtain ⟨v,hg',hv,hvt⟩ := (hh.and (hh'.and self_mem_nhdsWithin)).exists
    change v < t at hvt
    have hpσ := (mul_le_of_le_one_left (tilt h).1.le hp.2).trans_lt (tilt h).2
    have hf' : F E a b p v < 1-v := by
      have hpos := mul_pos (mul_pos (mul_pos (zero_lt_one.trans (M_gt h ha)) hb)
        (sub_pos.mpr hpσ)) (sub_pos.mpr hvt)
      have haux : (1-v)*(1-t)-F E a b p v*(1-t) =
          M E a*b*(1-p*σ E)*(t-v) := by
        conv_lhs => lhs; rhs; rw [← he]
        unfold F W; ring
      exact lt_of_mul_lt_mul_right (by linarith only [haux,hpos] :
        F E a b p v*(1-t) < (1-v)*(1-t)) (sub_nonneg.mpr hf.1.2)
    exact ⟨v,⟨⟨hv.le,hvt.le.trans hf.1.2⟩,hf'.le,(sub_neg.mp hg').le⟩,hf'⟩
  exact ⟨t,hf,hlt⟩

lemma decrease (h : 1 < E) (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (hs : 1 < p+q)
    (hf : Test E a b p q t) (hn : ¬Crossing E a b p q) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), p-d ∈ Icc (0:ℝ) 1 ∧ ∃ v, Test E a b (p-d) (q-d) v := by
  obtain ⟨v,hv,hlt⟩ := improve h ha hb hp hq hs hf hn
  have hc : ContinuousAt (fun d => F E a b (p-d) v) 0 := by unfold F; fun_prop
  have hh : ∀ᶠ d in 𝓝[>] (0:ℝ), F E a b (p-d) v < 1-v :=
    (hc.eventually (gt_mem_nhds (by simpa using hlt :
      F E a b (p-0) v < 1-v))).filter_mono nhdsWithin_le_nhds
  have h₀ : ∀ᶠ d in 𝓝[>] (0:ℝ), d < p :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (endpoint h ha hb hp hf).1)
  have h₁ : ∀ᶠ d in 𝓝[>] (0:ℝ), d < p+q-1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hs))
  filter_upwards [hh,h₀,h₁,self_mem_nhdsWithin] with d hd hdp hds hd₀
  change 0 < d at hd₀
  have hd' := mul_pos hd₀ (sub_pos.mpr hds)
  exact ⟨⟨(sub_pos.mpr hdp).le,(sub_le_self _ hd₀.le).trans hp.2⟩,v,hv.1,hd.le,
    (mono h ha hb hv.1 (by nlinarith only [hd']) (by nlinarith only [hd'])).trans hv.2.2⟩

theorem reduction (h : 1 < E) (ha : 0 < a) (hb : 0 < b) (hf : ∃ p q, OK E a b p q) :
    (∃ p ∈ Ioo (0:ℝ) 1, OK E a b p (1-p)) ∨
    ∃ p q, OK E a b p q ∧ 1 < p+q ∧ (Crossing E a b p q ∨ Crossing E b a q p) := by
  obtain ⟨p,q,ho,hmin⟩ := minimize hf
  rcases le_or_gt (p+q) 1 with hs|hs
  · exact Or.inl (project h ha hb ho hs)
  refine Or.inr ⟨p,q,ho,hs,?_⟩
  by_contra! hn
  obtain ⟨hp,hq,⟨t,ht⟩,u,hu⟩ := ho
  obtain ⟨d,⟨hr,ht'⟩,⟨hs',hu'⟩,hd⟩ := ((decrease h ha hb hp hq hs ht hn.1).and
    ((decrease h hb ha hq hp (by linarith) hu hn.2).and self_mem_nhdsWithin)).exists
  change 0 < d at hd
  linarith only [hd,hmin (p-d) (q-d) ⟨hr,hs',ht',hu'⟩]

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
end

/-! The exposed crossing and its realization by a persistent rival. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
open Set Real Filter Topology
variable {E a b p q t : ℝ}

def U (E p : ℝ) := 1-p*(1+σ E)
def cap (E : ℝ) := E/(2*E-1)
def Bound (E a b p : ℝ) := M E a * arc2D p b E ≤ 1

lemma cap_lt (h : 1 < E) : cap E < 1 :=
  (div_lt_one (by linarith : 0 < 2*E-1)).mpr (by linarith)
lemma cap_pos (h : 1 < E) : 0 < cap E :=
  div_pos (by linarith) (by linarith)
lemma cap_id (h : 1 < E) : cap E * (1+σ E) = 1 := by
  have he := zero_lt_one.trans h
  have h₂ : 0 < 2*E-1 := by linarith
  unfold cap σ; rw [div_mul_eq_mul_div, div_eq_iff h₂.ne']; field_simp; ring

lemma U_pos (h : 1 < E) : 0 < U E p ↔ p < cap E := by
  have h₀ := add_pos one_pos (tilt h).1
  unfold U
  rw [sub_pos]
  conv_lhs => rhs; rw [← cap_id h]
  exact mul_lt_mul_iff_left₀ h₀

lemma D_pos (h : 1 < E) (hb : 0 < b) (hp : p ∈ Ioo (0:ℝ) (cap E)) :
    0 < arc2D p b E := by
  have hm := (mul_le_of_le_one_left (tilt h).1.le (hp.2.trans (cap_lt h)).le).trans_lt (tilt h).2
  exact mul_pos (sub_pos.mpr hm) (add_pos one_pos
    (mul_pos (div_pos (mul_pos hp.1 (tilt h).1) ((U_pos h).mpr hp.2)) hb))

lemma cross_identity (hc : p*σ E = (1-p)*t) :
    U E p = (1-p)*(1-t) ∧
    ∀ q, G E a b p q t = F E a b p t := by
  constructor
  · unfold U; linarith
  intro q
  unfold G F
  congr 1
  linear_combination q*hc

lemma D_id (hc : p*σ E = (1-p)*t) (hp : p < 1) (ht : t < 1) :
    M E a * arc2D p b E * (1-t) = F E a b p t := by
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr ht
  change M E a * ((1-p*σ E)*(1+p*σ E/U E p*b)) * (1-t) = _
  rw [(cross_identity (a:=a) (b:=b) hc).1,hc]
  unfold F W
  rw [hc]; field_simp

lemma exposed (h : 1 < E) (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : 0 < q) (hc : Crossing E a b p q) :
    p ∈ Ioo (0:ℝ) (cap E) ∧ M E a*arc2D p b E = 1 := by
  obtain ⟨t,hf,h₁,h₂⟩ := hc
  obtain ⟨hp₀,ht⟩ := endpoint h ha hb hp hf
  have hw := (sub_pos.mpr ht).trans (weight h ha hb hf.1)
  have he := mul_left_cancel₀ hw.ne' (show W E a b t * _ = W E a b t * _
    from h₂.trans h₁.symm)
  have hpt : p*σ E = (1-p)*t := by
    apply mul_left_cancel₀ hq.ne'
    linarith
  have hp₁ : p < 1 := by
    by_contra! h'
    exact (mul_pos hp₀ (tilt h).1).not_ge (hpt.trans_le
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') hf.1.1))
  have hu := (cross_identity (a:=a) (b:=b) hpt).1
  refine ⟨⟨hp₀,(U_pos h).mp (hu.symm ▸ mul_pos (sub_pos.mpr hp₁) (sub_pos.mpr ht))⟩,?_⟩
  exact mul_right_cancel₀ (sub_pos.mpr ht).ne'
    ((D_id hpt hp₁ ht).trans (h₁.trans (one_mul _).symm))

lemma realize (h : 1 < E) (hp : p ∈ Ioo (0:ℝ) (cap E)) (hD : Bound E a b p)
    (q : ℝ) : ∃ t, Test E a b p q t := by
  have hp₁ := hp.2.trans (cap_lt h)
  let t := p*σ E/(1-p)
  have ht : 0 < t := div_pos (mul_pos hp.1 (tilt h).1) (sub_pos.mpr hp₁)
  have hu := (U_pos h).mpr hp.2
  have ht' : t < 1 := by
    unfold U at hu
    exact (div_lt_one (sub_pos.mpr hp₁)).mpr (by linarith)
  have hc : p*σ E = (1-p)*t := (mul_div_cancel₀ _ (sub_pos.mpr hp₁).ne').symm
  have hf : F E a b p t ≤ 1-t := by
    rw [← D_id hc hp₁ ht']
    exact mul_le_of_le_one_left (sub_pos.mpr ht').le hD
  exact ⟨t,⟨ht.le,ht'.le⟩,hf,((cross_identity hc).2 q).trans_le hf⟩

lemma saturation (h : 1 < E) (ha : 0 < a) :
    M E a * (1-(1-q)*σ E) ≤ 1 ↔ q ≤ arc1P2Star a E := by
  have hm := zero_lt_one.trans (M_gt h ha)
  have hE := zero_lt_one.trans h
  have hs := sub_pos.mpr h
  have he : M E a * (1-(1-q)*σ E)-1 = (E-1)/E*(q*M E a-(1-a)) := by
    unfold σ M; field_simp; ring
  change _ ↔ q ≤ (1-a)/M E a
  rw [← sub_nonpos,he,← mul_zero ((E-1)/E),mul_le_mul_iff_right₀ (div_pos hs hE),sub_nonpos,le_div_iff₀ hm]

lemma persistent (h : 1 < E) (ha : 0 < a) (_hb : 0 < b)
    (hq : q ∈ Ioo (0:ℝ) (cap E)) (hD : Bound E b a q)
    (hc : q ≤ arc1P2Star a E) : OK E a b 1 q := by
  have hk := (saturation h ha).mpr hc
  refine ⟨⟨zero_le_one,le_rfl⟩,⟨hq.1.le,(hq.2.trans (cap_lt h)).le⟩,
    ⟨0,⟨le_rfl,zero_le_one⟩,?_,?_⟩,realize h hq hD 1⟩
  · simp only [F,W,sub_zero,mul_zero,add_zero,mul_one,one_mul]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_of_le_one_left (tilt h).1.le (sub_le_self _ hq.1.le)) 1)
      (zero_lt_one.trans (M_gt h ha)).le).trans hk
  simpa [G,W] using hk

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
end

/-! Saturation constraint and uniqueness on the persistent-user arc. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
open Set Real Filter Topology
variable {E a b p q t : ℝ}

def high (E : ℝ) := (E-1)/(2*E-1)
lemma high_eq (h : 1 < E) : high E*(1+σ E) = σ E := by
  have hE := zero_lt_one.trans h
  have hh : 0 < 2*E-1 := by linarith
  unfold high σ; rw [div_mul_eq_mul_div,div_eq_iff hh.ne']; field_simp; ring
lemma high_lt (h : 1 < E) : high E < cap E :=
  (div_lt_div_iff_of_pos_right (by linarith : 0 < 2*E-1)).mpr (by linarith)

lemma interval_one (h : 1 < E) (ha : 0 < a) (hb : 0 < b)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : 0 < q) (hhi : q ≤ high E) (ht : Test E a b p q t) :
    q ≤ arc1P2Star a E ∧ (q = arc1P2Star a E → p = 1) := by
  have hs := (tilt h).1
  have ht' := (endpoint h ha hb hp ht).2
  have hq' := (hhi.trans_lt (high_lt h)).trans (cap_lt h)
  have hm := (mul_le_mul_of_nonneg_right hhi (add_pos one_pos hs).le).trans_eq (high_eq h)
  have hk : 0 < (1-q)*σ E-q*t := by nlinarith [mul_pos hq (sub_pos.mpr ht')]
  let c := 1-(1-q)*σ E
  have hc : 0 < c :=
    sub_pos.mpr ((mul_le_of_le_one_left hs.le (sub_le_self _ hq.le)).trans_lt (tilt h).2)
  have hw := (sub_pos.mpr ht').trans (weight h ha hb ht.1)
  have hmw : M E a*(1-t) ≤ W E a b t := by
    unfold W
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hb.le ht.1.1))
      (zero_lt_one.trans (M_gt h ha)).le
  have hf : M E a*c*(1-t) + W E a b t*(1-p)*((1-q)*σ E-q*t) ≤ 1-t := by
    have he : G E a b p q t =
        W E a b t*c + W E a b t*(1-p)*((1-q)*σ E-q*t) := by unfold G c; ring
    rw [mul_right_comm]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right hmw hc.le)
      _).trans (he.ge.trans ht.2.2)
  have hqstar : q ≤ arc1P2Star a E :=
    (saturation h ha).mp ((mul_le_iff_le_one_left (sub_pos.mpr ht')).mp
      ((le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg hw.le (sub_nonneg.mpr hp.2)) hk.le)).trans hf))
  refine ⟨hqstar,?_⟩
  intro he
  have heq : M E a*c = 1 := by
    have he' : q*M E a = 1-a := (eq_div_iff (zero_lt_one.trans (M_gt h ha)).ne').mp he
    have hE := zero_lt_one.trans h
    have hg : M E a*c - 1 = (E-1)/E*(q*M E a-(1-a)) := by unfold c σ M; field_simp; ring
    rw [he',sub_self,mul_zero] at hg
    exact sub_eq_zero.mp hg
  rw [heq,one_mul] at hf
  by_contra hn
  have hp₁ := hp.2.lt_of_ne hn
  exact (lt_add_of_pos_right _ (mul_pos (mul_pos hw (sub_pos.mpr hp₁)) hk)).not_ge hf

lemma U_B (h : 1 < E) : U E (arc2P2B a E) = arc2Ustar a E := by
  change 1-cap E*(1-arc2Ustar a E)*(1+σ E) = _
  rw [mul_right_comm,cap_id h,one_mul,sub_sub_cancel]

lemma B_range (h : 1 < E) (ha : 0 < a) (ha' : a < 1) :
    arc2P2B a E ∈ Ioo (0:ℝ) (cap E) := by
  obtain ⟨h₀,h₁,_⟩ := thm6_arc2_amgm h ha ha'
  exact ⟨mul_pos (cap_pos h) (sub_pos.mpr h₁),
    (U_pos h).mp ((U_B h).trans_gt h₀)⟩

lemma D_anti (h : 1 < E) (ha : 0 < a) (ha' : a < 1)
    (hp : p < q) (hq : q ≤ arc2P2B a E) :
    arc2D q a E < arc2D p a E := by
  have h₀ := add_pos one_pos (tilt h).1
  have h₁ : U E q < U E p := sub_lt_sub_left (mul_lt_mul_of_pos_right hp h₀) _
  have h₂ : arc2Ustar a E ≤ U E q :=
    (U_B h).symm.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_right hq h₀.le) _)
  have hu := (thm6_arc2_amgm h ha ha').1
  have hq' := hu.trans_le h₂
  have hp' := hq'.trans h₁
  have hs := mul_lt_mul_of_pos_left h₁ hq'
  have hc : 1 < (2*E-1)/(E-1) := (one_lt_div (sub_pos.mpr h)).mpr (by linarith)
  have hd : 0 < 2*E-1-(E-1)*a := by nlinarith
  have hsq : E*a/(2*E-1-(E-1)*a) < U E p * U E q := by
    rw [mul_comm (U E p),← Real.sq_sqrt (div_pos (mul_pos (zero_lt_one.trans h) ha) hd).le]
    rw [sq]; exact (mul_self_le_mul_self hu.le h₂).trans_lt hs
  rw [← sub_neg,arc2D_eq_arc2Du h hq',arc2D_eq_arc2Du h hp']
  change arc2Du (U E q) a E - arc2Du (U E p) a E < 0
  rw [arc2Du_sub h ha' hq' hp']
  exact mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (pow_pos (inv_pos.mpr (zero_lt_one.trans hc)) 2)
      (sub_pos.mpr (ha'.trans hc))) (sub_pos.mpr h₁))
    (sub_neg.mpr ((div_lt_one (mul_pos hq' hp')).mpr (by rw [mul_comm (U E q)]; exact hsq)))

lemma bound_iff (h : 1 < E) (ha : 0 < a) (hq : q ∈ Ioo (0:ℝ) (cap E)) :
    Bound E b a q ↔ b ≤ 1/(E-1)*(1/arc2D q a E-1) := by
  unfold Bound M
  rw [← le_div_iff₀ (D_pos h ha hq),← le_sub_iff_add_le',one_div (E-1),
    le_inv_mul_iff₀ (sub_pos.mpr h)]

lemma bound_strict (h : 1 < E) (ha : 0 < a) (hp : p ∈ Ioo (0:ℝ) (cap E))
    (hq : q ∈ Ioo (0:ℝ) (cap E)) (hlt : arc2D p a E < arc2D q a E)
    (hb : Bound E b a q) : b < 1/(E-1)*(1/arc2D p a E-1) := by
  exact ((bound_iff h ha hq).mp hb).trans_lt
    (mul_lt_mul_of_pos_left (sub_lt_sub_right
      (one_div_lt_one_div_of_lt (D_pos h ha hp) hlt) 1) (one_div_pos.mpr (sub_pos.mpr h)))

theorem closure (h : 2 < E) (ha : lam1Join E ≤ a) (ha' : a < 1) (hb : 0 < b)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) (cap E))
    (ht : ∃ t, Test E a b p q t) (hD : Bound E b a q) :
    b ≤ arc1Lam2 a E ∧ (b = arc1Lam2 a E → p = 1 ∧ q = arc1P2Star a E) := by
  have hE : 1 < E := by linarith
  have ha₀ := (joinRootV_props h).2.2.2.2.1.trans_le ha
  obtain ⟨hstar,hh,_,hhi,hhi'⟩ := lem1_arc1_closure h ha ha'
  have hpstar : arc1P2Star a E ∈ Ioo (0:ℝ) (cap E) :=
    ⟨div_pos (sub_pos.mpr ha') (zero_lt_one.trans (M_gt hE ha₀)),
      hstar.trans_lt (hh.trans (high_lt hE))⟩
  suffices hs : b < arc1Lam2 a E ∨ (Bound E b a (arc1P2Star a E) ∧ p = 1 ∧ q = arc1P2Star a E) by
    rcases hs with hl|⟨hm,he⟩
    · exact ⟨hl.le,fun he => False.elim (hl.ne he)⟩
    exact ⟨(bound_iff hE ha₀ hpstar).mp hm,fun _ => he⟩
  rcases le_total q (high E) with h₁|h₂
  · obtain ⟨_,ht⟩ := ht
    obtain ⟨hle,he⟩ := interval_one hE ha₀ hb hp hq.1 h₁ ht
    rcases hle.eq_or_lt with heq|hlt
    · exact Or.inr ⟨heq ▸ hD,he heq,heq⟩
    exact Or.inl (bound_strict hE ha₀ hpstar hq (D_anti hE ha₀ ha' hlt hstar) hD)
  exact Or.inl (bound_strict hE ha₀ hpstar hq (hhi.trans_le (hhi' _ h₂ hq.2)) hD)

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
end

/-! Exact decomposition at the simultaneous Bernoulli MGF tests.
There is no stationary-law assumption built into the feasibility definition. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
open Set Real Filter Topology
variable {E a b p q t : ℝ}

def Region (E a b : ℝ) :=
  b ≤ arc2Lam2 a E ∧ (2 < E → lam1Join E ≤ a → b ≤ arc1Lam2 a E)

lemma B_id (h : 1 < E) (ha : 0 < a) (ha' : a < 1) :
    Bound E b a (arc2P2B a E) ↔ b ≤ arc2Lam2 a E := by
  obtain ⟨h₀,_,_,hd,_⟩ := thm6_arc2_amgm h ha ha'
  have hu := U_B (a:=a) h
  have he : arc2D (arc2P2B a E) a E = arc2Du (arc2Ustar a E) a E :=
    (arc2D_eq_arc2Du h (hu.trans_gt h₀)).trans (congrArg (fun u => arc2Du u a E) hu)
  rw [bound_iff h ha (B_range h ha ha'),he,hd,one_div (_ / _),inv_div]
  rfl

lemma B_optimal (h : 1 < E) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b)
    (hq : q ∈ Ioo (0:ℝ) (cap E)) (hd : Bound E b a q) : b ≤ arc2Lam2 a E := by
  obtain ⟨hu,_,hm,_⟩ := thm6_arc2_amgm h ha ha'
  have hu' := (U_B (a:=a) h).trans_gt hu
  have hq' := (U_pos h).mpr hq.2
  apply (B_id h ha ha').mp
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_lt_one.trans (M_gt h hb)).le) hd
  have hl : arc2Du (U E (arc2P2B a E)) a E ≤ arc2Du (U E q) a E := by
    rw [U_B h]; exact hm _ hq'
  rw [arc2D_eq_arc2Du h hu',arc2D_eq_arc2Du h hq']
  exact hl

lemma B_sat (h : 1 < E) (ha : 0 < a) (ha' : a < 1)
    (hn : ¬(2 < E ∧ lam1Join E ≤ a)) : arc2P2B a E ≤ arc1P2Star a E := by
  obtain ⟨hu,_,_,_,hx,hx₂⟩ := thm6_arc2_amgm h ha ha'
  have hp := (B_range h ha ha').1
  have hl : E < x1SatClosed (arc2Ustar a E) E := by
    rcases lt_or_ge 2 E with hh|hh
    · obtain ⟨hv,_,_,he,_⟩ := joinRootV_props hh
      have hv₀ := zero_lt_one.trans hv
      have hj : a < lam1Join E := lt_of_not_ge (fun h' => hn ⟨hh,h'⟩)
      unfold lam1Join at hj
      have he₀ : 0 < E*(joinRootV E)^2+E-1 := by nlinarith [mul_pos (zero_lt_one.trans h) (sq_pos_of_pos hv₀)]
      rw [lt_div_iff₀ he₀] at hj
      have hus : arc2Ustar a E < (joinRootV E)⁻¹ := by
        have hd : 0 < 2*E-1-(E-1)*a := by nlinarith
        apply lt_of_pow_lt_pow_left₀ (n:=2) (inv_pos.mpr hv₀).le
        unfold arc2Ustar
        rw [Real.sq_sqrt (div_pos (mul_pos (zero_lt_one.trans h) ha) hd).le,inv_pow,
          ← one_div,div_lt_div_iff₀ hd (sq_pos_of_pos hv₀)]
        linarith
      exact he.symm.trans_lt (x1SatClosed_strictAnti h hu hus)
    exact hh.trans_lt hx₂
  rw [← hx,lt_div_iff₀ (mul_pos ha hp)] at hl
  exact (le_div_iff₀ (zero_lt_one.trans (M_gt h ha))).mpr (by unfold M; linarith)

lemma attain (h : 1 < E) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b)
    (hr : Region E a b) : ∃ q, OK E a b 1 q := by
  by_cases hh : 2 < E ∧ lam1Join E ≤ a
  · obtain ⟨hs,_⟩ := lem1_arc1_closure hh.1 hh.2 ha'
    have hq : arc1P2Star a E ∈ Ioo (0:ℝ) (cap E) :=
      ⟨div_pos (sub_pos.mpr ha') (zero_lt_one.trans (M_gt h ha)),hs.trans_lt (B_range h ha ha').2⟩
    exact ⟨_,persistent h ha hb hq ((bound_iff h ha hq).mpr (hr.2 hh.1 hh.2)) le_rfl⟩
  exact ⟨_,persistent h ha hb (B_range h ha ha') ((B_id h ha ha').mpr hr.1)
    (B_sat h ha ha' hh)⟩

lemma swap (hf : OK E a b p q) : OK E b a q p :=
  ⟨hf.2.1,hf.1,hf.2.2.2,hf.2.2.1⟩

lemma from_cross (h : 1 < E) (ha : 0 < a) (ha' : a < 1) (hb : 0 < b)
    (hf : OK E a b p q) (hc : Crossing E b a q p) : Region E a b := by
  obtain ⟨t,ht⟩ := hf.2.2.1
  obtain ⟨hq,he⟩ := exposed h hb ha hf.2.1 (endpoint h ha hb hf.1 ht).1 hc
  exact ⟨B_optimal h ha ha' hb hq he.le,fun hE hj =>
    (closure hE hj ha' hb hf.1 hq hf.2.2.1 he.le).1⟩

theorem three_arc (h : 1 < E) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    (∃ p q, OK E a b p q) ↔ Region E a b ∨ Region E b a ∨
      ∃ p ∈ Ioo (0:ℝ) 1, OK E a b p (1-p) := by
  constructor
  · intro hf
    rcases reduction h ha.1 hb.1 hf with h₁|⟨p,q,hpq,_,hc|hc⟩
    · exact Or.inr (Or.inr h₁)
    · exact Or.inr (Or.inl (from_cross h hb.1 hb.2 ha.1 (swap hpq) hc))
    exact Or.inl (from_cross h ha.1 ha.2 hb.1 hpq hc)
  rintro (h₁|h₁|⟨p,_,hp⟩)
  · exact ⟨1,attain h ha.1 ha.2 hb.1 h₁⟩
  · obtain ⟨q,hq⟩ := attain h hb.1 hb.2 ha.1 h₁
    exact ⟨_,_,swap hq⟩
  exact ⟨_,_,hp⟩

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
end

/-! Uniform high-QoS expansion directly from the simultaneous Bernoulli tests. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
open Set Real Filter Topology
variable {E a p q t s : ℝ}

def rates (E : ℝ) := {a : ℝ | a ∈ Ioo (0:ℝ) 1 ∧ ∃ p q, OK E a a p q}
def lower (s : ℝ) := s^2/2*(1-2*s)
def upper (s : ℝ) := s^2/2*(1-2*s+10*s^2)

lemma symmetric_interior (h : 1 < E) (ha : 0 < a) (hp : 0 ≤ p)
    (hq : p ≤ q) (ht : Test E a a p q t) : G E a a (1/2) (1/2) t ≤ 1-t := by
  have hw := (sub_nonneg.mpr ht.1.2).trans (weight h ha ha ht.1).le
  have hσ := (tilt h).1
  unfold G
  rcases le_total ((4*p-1)*σ E) t with he|he
  · exact le_trans (mul_le_mul_of_nonneg_left (show
      1-1/2*(1-1/2)*σ E-1/2*(1-1/2)*t ≤ 1-p*σ E by linarith) hw) ht.2.1
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hw) ht.2.2
  rcases le_total (q*(1-p)) (1/4) with hl|hl
  · have hm : p*(1-q) ≤ 1/4 := by nlinarith [sq_nonneg (2*p-1)]
    linarith only [mul_le_mul_of_nonneg_right hm hσ.le,mul_le_mul_of_nonneg_right hl ht.1.1]
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hl),
    mul_nonneg (mul_nonneg (hp.trans hq) (sq_nonneg (2*p-1))) hσ.le]

lemma reduce_rate (h : 1 < E) (hr : a ∈ rates E) :
    ∃ t, t ∈ Ico (0:ℝ) 1 ∧ G E a a (1/2) (1/2) t ≤ 1-t := by
  obtain ⟨⟨ha,_⟩,p,q,hp,hq,⟨t,ht⟩,u,hu⟩ := hr
  rcases le_total p q with hh|hh
  · exact ⟨t,⟨ht.1.1,(endpoint h ha ha hp ht).2⟩,symmetric_interior h ha hp.1 hh ht⟩
  exact ⟨u,⟨hu.1.1,(endpoint h ha ha hq hu).2⟩,symmetric_interior h ha hq.1 hh hu⟩

lemma lower_rate (h : 1 < E) (hs : 0 < s) (hs' : s ≤ 1/8) (he : E⁻¹ = s^2/2) :
    lower s ∈ rates E := by
  have h₀ : 0 < 1-2*s := by linarith
  have h₁ : s^2/2 < 1 := he ▸ inv_lt_one_of_one_lt₀ h
  have ha : 0 < lower s := mul_pos (by positivity) h₀
  have ha' : lower s ≤ s^2/2 := mul_le_of_le_one_right (by positivity) (by linarith)
  have hm : M E (lower s) ≤ 2-2*s := by
    have he' : E*(s^2/2) = 1 := by rw [← he,mul_inv_cancel₀ (zero_lt_one.trans h).ne']
    unfold M lower
    linarith only [mul_pos (show 0 < s^2/2 by positivity) h₀,
      congrArg (fun u : ℝ => u*(1-2*s)) he']
  have hw : W E (lower s) (lower s) (1-s) ≤ (2-2*s)*(s*(1+s/2)) := by
    unfold W
    have hn := mul_nonneg ha.le (show 0 ≤ 1-s by linarith)
    exact mul_le_mul hm (by nlinarith [mul_pos ha hs]) (by linarith) (by linarith)
  have hg : G E (lower s) (lower s) (1/2) (1/2) (1-s) ≤ 1-(1-s) := by
    unfold G σ
    rw [he]
    refine (mul_le_mul_of_nonneg_right hw (by nlinarith [sq_nonneg s])).trans ?_
    linarith only [show 0 < s^3 by positivity,show 0 < s^4 by positivity,show 0 < s^5 by positivity]
  have ht : 1-s ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hf : Test E (lower s) (lower s) (1/2) (1/2) (1-s) := by
    refine ⟨ht,?_,hg⟩
    have hw' := (sub_nonneg.mpr ht.2).trans (weight h ha ha ht).le
    refine (mul_le_mul_of_nonneg_left ?_ hw').trans hg
    change 1-1/2*σ E ≤ 1-1/2*(1-1/2)*σ E-1/2*(1-1/2)*(1-s)
    unfold σ; rw [he]; nlinarith
  have hp : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num
  exact ⟨⟨ha,ha'.trans_lt h₁⟩,1/2,1/2,hp,hp,⟨_,hf⟩,_,hf⟩

lemma upper_rate (h : 1 < E) (hs : 0 < s) (hs' : s ≤ 1/8) (he : E⁻¹ = s^2/2)
    (hr : a ∈ rates E) : a ≤ upper s := by
  rcases le_total a (lower s) with hl|hl
  · exact hl.trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg s]) (by positivity))
  obtain ⟨t,⟨ht,ht'⟩,hg⟩ := reduce_rate h hr
  have ha := hr.1.1
  have hm := zero_lt_one.trans (M_gt h ha)
  let u := 1-t
  have hu : 0 < u := sub_pos.mpr ht'
  have hg' : M E a * ((u+a*t)*(2+E⁻¹+u)) ≤ 4*u := by
    unfold G W σ at hg
    unfold u; linarith
  have h₁ : M E a ≤ 2 := by
    have hl' : 2*u ≤ (u+a*t)*(2+E⁻¹+u) := by
      have he' := inv_pos.mpr (zero_lt_one.trans h)
      nlinarith [mul_nonneg ha.le ht,mul_pos (show 0 < u+a*t by positivity) (add_pos he' hu)]
    apply le_of_mul_le_mul_right _ hu
    linarith only [hg',mul_le_mul_of_nonneg_left hl' hm.le]
  have ha' : a ≤ s^2 := by
    have h' : a*E ≤ 2 := by unfold M at h₁; linarith [hr.1.2]
    have h'' := mul_le_mul_of_nonneg_right h' (inv_pos.mpr (zero_lt_one.trans h)).le
    rw [mul_inv_cancel_right₀ (zero_lt_one.trans h).ne',he] at h''
    linarith
  let d := 1+s-3*s^2
  have hd : 0 < d := by unfold d; nlinarith
  have hg₀ : 2*u*d ≤ (u+a*t)*(2+E⁻¹+u) := by
    have hsq : 2*s*u*(1-2*s) ≤ 2*a+u^2 := by
      unfold lower at hl
      nlinarith only [hl,mul_nonneg (sq_nonneg (s-u)) (show 0 ≤ 1-2*s by linarith),
        mul_nonneg hs.le (sq_nonneg u)]
    have h₀ := mul_nonneg (show 0 ≤ u+a*t by positivity) (inv_pos.mpr (zero_lt_one.trans h)).le
    have h₁ := mul_nonneg (mul_nonneg ha.le ht) hu.le
    have h₂ := mul_le_mul_of_nonneg_right ha' hu.le
    unfold d u at *
    linarith only [hsq,h₀,h₁,h₂]
  have hm' : M E a*d ≤ 2 := by
    apply le_of_mul_le_mul_right _ hu
    linarith only [hg',mul_le_mul_of_nonneg_left hg₀ hm.le]
  have hb : M E a ≤ 2-2*s+9*s^2 := by
    apply le_of_mul_le_mul_right _ hd
    unfold d at *
    linarith only [hm',mul_nonneg (show 0 ≤ 15-27*s by linarith) (show 0 ≤ s^3 by positivity),
      sq_nonneg s]
  have hh : E*a ≤ 1-2*s+10*s^2 := by unfold M at hb; linarith
  unfold upper
  rw [← he,le_inv_mul_iff₀ (zero_lt_one.trans h)]
  exact hh

theorem quantitative (h : 1 < E) (hs : 0 < s) (hs' : s ≤ 1/8) (he : E⁻¹ = s^2/2) :
    lower s ≤ sSup (rates E) ∧ sSup (rates E) ≤ upper s := by
  have hu {a : ℝ} (ha : a ∈ rates E) := upper_rate h hs hs' he ha
  have hl := lower_rate h hs hs' he
  exact ⟨le_csSup ⟨_,fun _ hr => hu hr⟩ hl,csSup_le ⟨_,hl⟩ (fun _ hr => hu hr)⟩

open Asymptotics

def slack (δ : ℝ) := √2 * exp (-(δ/2))
def scaled (δ : ℝ) := sSup (rates (exp δ)) / exp (-δ)

lemma slack_limit : Tendsto slack atTop (𝓝 0) := by
  have ht : Tendsto (fun δ : ℝ => -(δ/2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const (by norm_num : (0:ℝ)<2) tendsto_id)
  unfold slack
  simpa [Function.comp_def] using (tendsto_exp_atBot.comp ht).const_mul (√2)

lemma slack_sq (δ : ℝ) : exp (-δ) = slack δ ^2/2 := by
  unfold slack
  rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq,← exp_add,
    show -(δ/2)+ -(δ/2) = -δ by ring]
  ring

lemma qos_control {δ : ℝ} (hd : 128 ≤ exp δ) :
    0 ≤ scaled δ - (1-2*slack δ) ∧ scaled δ - (1-2*slack δ) ≤ 20*exp (-δ) := by
  have hh := slack_sq δ
  have hp : 0 < slack δ := by unfold slack; positivity
  have hhi : slack δ ≤ 1/8 := by
    have hu : exp (-δ) ≤ (128:ℝ)⁻¹ := by
      rw [exp_neg]; exact (inv_le_inv₀ (exp_pos δ) (by norm_num)).mpr hd
    nlinarith
  obtain ⟨hl,hu⟩ := quantitative (show 1 < exp δ by linarith) hp hhi
    (by rw [← exp_neg]; exact hh)
  unfold lower at hl
  unfold upper at hu
  rw [← hh] at hl hu
  unfold scaled
  rw [sub_nonneg,le_div_iff₀ (exp_pos _),sub_le_iff_le_add,div_le_iff₀ (exp_pos _)]
  constructor
  · linarith
  rw [show 20 * exp (-δ) = 10*slack δ^2 by linarith]
  linarith

theorem hierarchy :
    (fun δ => scaled δ - (1-2*√2*exp (-(δ/2)))) =O[atTop] (fun δ => exp (-δ)) ∧
    Tendsto (fun δ => sSup (rates (exp δ)) / lamSymRtdma δ) atTop (𝓝 1) := by
  have hv := tendsto_exp_atTop.eventually (eventually_ge_atTop 128)
  have ho : Tendsto (fun δ => exp (-δ)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hu : Tendsto (fun δ => 20*exp (-δ)) atTop (𝓝 0) := by
    simpa using ho.const_mul 20
  constructor
  · apply isBigO_iff.mpr
    refine ⟨20,?_⟩
    filter_upwards [hv] with δ hδ
    obtain ⟨hl,h⟩ := qos_control hδ
    unfold slack at hl
    rw [Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc,abs_of_nonneg hl,abs_of_pos (exp_pos _)]
    exact h
  have ht : Tendsto (fun δ => scaled δ - (1-2*slack δ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (hv.mono fun _ h => (qos_control h).1) (hv.mono fun _ h => (qos_control h).2)
  have hs : Tendsto scaled atTop (𝓝 1) := by
    simpa using ht.add ((slack_limit.const_mul 2).const_sub 1)
  have hg := hs.div thm7_high_qos_hierarchy.1 one_ne_zero
  rw [div_one] at hg
  refine hg.congr' (Eventually.of_forall fun δ => ?_)
  unfold scaled
  exact div_div_div_cancel_right₀ (exp_pos (-δ)).ne' _ _

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
end
