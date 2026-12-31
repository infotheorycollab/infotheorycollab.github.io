import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.CollisionLoad

/-! On an axis the active user always transmits. The actual stationary
law has just two atoms. Include these loads in the three-arc region. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc.Slot
open Set Filter Topology Real Inputs
variable {a b p q d E : ℝ} {z : S}

def atom (a : ℝ) (z u : S) :=
  (if u=(0,0) then 1-a else 0) + (if u=z then a else 0)

lemma atoms (a : ℝ) (z : S) (f : S → ℝ) :
    HasSum (fun u => atom a z u * f u) ((1-a)*f (0,0)+a*f z) := by
  convert (hasSum_ite_eq' (0,0) ((1-a)*f (0,0))).add (hasSum_ite_eq' z (a*f z)) using 1
  funext u
  unfold atom
  rw [add_mul]
  split_ifs <;> subst_vars <;> simp_all

lemma axis (ha : a ∈ Ico (0:ℝ) 1) (he : eligible p q b E) (hz : worst z ≤ 1)
    (h : ∀ (f : S → ℝ), ∀ u : S, u=(0,0) ∨ u=z →
      ∑ w, prob p q b E u w*f (step u w) = (1-a)*f (0,0)+a*f z) :
    Target p q b E d := by
  have hn (u : S) : 0 ≤ atom a z u := by
    unfold atom;split_ifs <;> linarith [ha.1,ha.2]
  have ht : HasSum (atom a z) 1 := by simpa using atoms a z (fun _ => 1)
  have hi (f : S → ℝ) :
      HasSum (fun u => atom a z u * ∑ w, prob p q b E u w*f (step u w))
        (∑' u, atom a z u*f u) := by
    rw [(atoms a z f).tsum_eq]
    convert atoms a z (fun u => ∑ w, prob p q b E u w*f (step u w)) using 1
    rw [h _ _ (Or.inl rfl),h _ _ (Or.inr rfl)];ring
  let L : Law p q b E := ⟨atom a z,hn,ht,fun f _ _ => hi f⟩
  refine ⟨he,L,Or.inl ?_⟩
  filter_upwards [eventually_gt_atTop 1] with n hn'
  unfold tail
  suffices (fun u => if n ≤ worst u then L.mass u else 0) = (fun _ => 0) by rw [this];simp
  funext u
  change (if n ≤ worst u then atom a z u else 0) = 0
  unfold atom
  split_ifs with h₁ h₂ h₃ <;> try rfl
  all_goals simp_all [worst] <;> omega

lemma left_axis (ha : a ∈ Ico (0:ℝ) 1) (d : ℝ) : Target a 0 1 ((1-a)/2) d := by
  have hq : (1-a)/2 ∈ Ioc (0:ℝ) 1 := by constructor <;> linarith [ha.1,ha.2]
  have hs : a < 1*(1-(1-a)/2) := by linarith [ha.2]
  have hs' : 0 < (1-a)/2-((1-a)/2-(1-a)/2*(1-1))*(a/(1*(1-(1-a)/2))) := by
    have hh := (div_lt_one (ha.1.trans_lt hs)).mpr hs
    simp only [sub_self,mul_zero,sub_zero]
    exact sub_pos.mpr (mul_lt_of_lt_one_right hq.1 hh)
  refine axis (z:=(1,0)) ha ⟨⟨zero_lt_one,le_rfl⟩,hq,Or.inr ⟨ha.1.trans_lt hs,hs,hs'⟩⟩
    (by decide) ?_
  rintro f u (rfl|rfl) <;>
    simp [Fintype.sum_prod_type,Fintype.sum_option,prob,serve,step,bern,tx] <;> ring
lemma right_axis (ha : a ∈ Ico (0:ℝ) 1) (d : ℝ) : Target 0 a ((1-a)/2) 1 d := by
  have hq : (1-a)/2 ∈ Ioc (0:ℝ) 1 := by constructor <;> linarith [ha.1,ha.2]
  have hs : a < 1*(1-(1-a)/2) := by linarith [ha.2]
  have hs' : 0 < (1-a)/2-((1-a)/2-(1-a)/2*(1-1))*(a/(1*(1-(1-a)/2))) := by
    have hh := (div_lt_one (ha.1.trans_lt hs)).mpr hs
    simp only [sub_self,mul_zero,sub_zero]
    exact sub_pos.mpr (mul_lt_of_lt_one_right hq.1 hh)
  refine axis (z:=(0,1)) ha ⟨hq,⟨zero_lt_one,le_rfl⟩,Or.inl ⟨ha.1.trans_lt hs,hs,hs'⟩⟩
    (by decide) ?_
  rintro f u (rfl|rfl) <;>
    simp [Fintype.sum_prod_type,Fintype.sum_option,prob,serve,step,bern,tx] <;> ring

lemma region_axis (h : 1 < E) (ha : a ∈ Ico (0:ℝ) 1) : Region E a 0 := by
  rcases ha.1.eq_or_lt with he|he
  · subst a
    refine ⟨?_,fun hh hj => ?_⟩
    · unfold arc2Lam2
      have hx : 0 < E := by linarith
      have hy : 0 < 2*E-1 := by linarith
      simp only [mul_zero,sub_zero,sqrt_zero,add_zero,sq_sqrt (mul_pos hx hy).le]
      exact mul_nonneg (one_div_pos.mpr (sub_pos.mpr h)).le (sub_nonneg.mpr
        ((one_le_div (mul_pos hx hy)).mpr (by nlinarith)))
    exact False.elim ((joinRootV_props hh).2.2.2.2.1.not_ge hj)
  have hz {q : ℝ} (hq : 0 < q) (hq' : q ≤ arc2P2B a E) : Bound E 0 a q := by
    simpa [Bound,M,arc2D] using (D_anti h he ha.2 hq hq').le
  refine ⟨(B_id h he ha.2).mp (hz (B_range h he ha.2).1 le_rfl),?_⟩
  intro hh hj
  have hq := (lem1_arc1_closure hh hj ha.2).1
  have hq' : 0 < arc1P2Star a E :=
    div_pos (sub_pos.mpr ha.2) (zero_lt_one.trans (M_gt h he))
  exact (bound_iff h he ⟨hq',hq.trans_lt (B_range h he ha.2).2⟩).mp (hz hq' hq)


lemma full_support (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hd : 0 < d) : Target a b p q d ↔ supports (exp d) a b p q := by
  refine ⟨?_,realized ha hb hd⟩
  intro ht
  obtain ⟨h,L,hL⟩ := achieved ha hb ht
  have hhalf : 0 < d/2 := by linarith
  have hh := (h.criterion L (one_lt_exp_iff.mpr hhalf)).mpr (h.pass L hhalf hL (by linarith))
  obtain ⟨⟨r,_,hr⟩,s,_,hs⟩ := hh
  obtain ⟨t,ht',ht⟩ := hL
  have hr' := le_of_tendsto_of_tendsto' ht hr (fun n => (h.compare L n).2.trans (min_le_left _ _))
  have hs' := le_of_tendsto_of_tendsto' ht hs (fun n => (h.compare L n).2.trans (min_le_right _ _))
  rw [← log_exp d] at ht'
  exact ⟨h,L,⟨r,ht'.trans hr',hr⟩,s,ht'.trans hs',hs⟩

theorem full_region (hd : 0 < d) (ha : a ∈ Ico (0:ℝ) 1) (hb : b ∈ Ico (0:ℝ) 1) :
    (a,b) ∈ Ceff d ↔ Region (exp d) a b ∨ Region (exp d) b a ∨
      ∃ p ∈ Ioo (0:ℝ) 1, Target a b p (1-p) d := by
  have h₁ := one_lt_exp_iff.mpr hd
  rcases ha.1.eq_or_lt with he|he
  · subst a
    exact iff_of_true ⟨ha,hb,fun c _ => ⟨_,_,right_axis hb c⟩⟩ (Or.inr (Or.inl (region_axis h₁ hb)))
  rcases hb.1.eq_or_lt with hf|hf
  · subst b
    exact iff_of_true ⟨ha,hb,fun c _ => ⟨_,_,left_axis ha c⟩⟩ (Or.inl (region_axis h₁ ha))
  have ha' : a ∈ Ioo (0:ℝ) 1 := ⟨he,ha.2⟩
  have hb' : b ∈ Ioo (0:ℝ) 1 := ⟨hf,hb.2⟩
  simp only [attained ha' hb' hd,full_support ha' hb' hd]
  exact stationary_three_arc h₁ ha' hb'

lemma diagonal (hd : 0 < d) (h : (a,a) ∈ Ceff d) : a < 1/4 := by
  rcases h.1.1.eq_or_lt with he|he
  · change 0 = a at he
    rw [← he];norm_num
  have ha : a ∈ Ioo (0:ℝ) 1 := ⟨he,h.1.2⟩
  obtain ⟨p,q,hpq⟩ := (attained ha ha hd).mp h
  obtain ⟨⟨hp,hq,hs⟩,_⟩ := realized ha ha hd hpq
  exact quarter he ⟨hp.1.le,hp.2⟩ ⟨hq.1.le,hq.2⟩ hs

theorem nonconvex (hd : 0 < d) : ¬Convex ℝ (Ceff d) := by
  have ha : 1-(1/4:ℝ) ∈ Ico (0:ℝ) 1 := by constructor <;> norm_num
  have hb : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  exact thm6_strict_nonconvex (eps:=1/4) (by norm_num)
    ⟨ha,hb,fun c _ => ⟨_,_,left_axis ha c⟩⟩ ⟨hb,ha,fun c _ => ⟨_,_,right_axis ha c⟩⟩
    (fun _ => diagonal hd)

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc.Slot
end
