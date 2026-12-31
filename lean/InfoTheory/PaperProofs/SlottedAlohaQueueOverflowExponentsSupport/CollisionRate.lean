import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.CollisionFoster

/-! Exact stationary collision test for positive Bernoulli inputs and
arbitrary positive controls, including one persistent user. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
open Real Set Filter Topology Drift
variable {a b p q r s x y : ℝ} {S Ω : Type*}

lemma bounded_test (ha : 0 < a) (hb : 0 < b) (hp : p ∈ Ioc (0:ℝ) 1)
    (hq : q ∈ Ioc (0:ℝ) 1) :
    BddAbove {x : ℝ | 1 < x ∧ T a b p q x} := by
  let r := p*(1-q)
  let s := q*(1-p)
  have h := probs ⟨hp.1.le,hp.2⟩ ⟨hq.1.le,hq.2⟩
  have h₀ : 0 < 1-r-s := by
    unfold r s
    nlinarith [mul_pos hp.1 hq.1,mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)]
  refine ⟨1+1/(a*(1-r-s)),?_⟩
  rintro x ⟨hx,y,hy,_,hi⟩
  have hxy : 1-r-s ≤ 1-r*σ x-s*σ y :=
    sub_le_sub (sub_le_sub le_rfl (mul_le_of_le_one_right h.1 (tilt hx).2.le))
      (mul_le_of_le_one_right h.2.1 (sigma_mono hy).2.le)
  have h₁ : (x-1)*a ≤ M x a*M y b := (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_right (zero_le_one.trans (M_gt hx ha).le) (M_one hb.le hy))
  rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ (mul_pos ha h₀),← mul_assoc]
  exact (mul_le_mul h₁ hxy h₀.le ((mul_nonneg (sub_nonneg.mpr hx.le) ha.le).trans h₁)).trans hi

lemma maximum (ha : 0 < a) (hb : 0 < b) (hp : p ∈ Ioc (0:ℝ) 1)
    (hq : q ∈ Ioc (0:ℝ) 1) (hx : 1 < x) (ht : T a b p q x) :
    ∃ u, x ≤ u ∧ IsGreatest {v : ℝ | 1 < v ∧ T a b p q v} u := by
  let A := {v : ℝ | 1 < v ∧ T a b p q v}
  have hb' := bounded_test ha hb hp hq
  have hm := le_csSup hb' (show x ∈ A from ⟨hx,ht⟩)
  have hs := hx.trans_le hm
  refine ⟨sSup A,hm,⟨hs,?_⟩,fun y hy => le_csSup hb' hy⟩
  by_contra hn
  obtain ⟨c,hc,hf,hi⟩ := separate ha hb ⟨hp.1.le,hp.2⟩ ⟨hq.1.le,hq.2⟩ hs hn
  obtain ⟨l,r,hmem,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (margin hs hc hf hi)
  obtain ⟨v,hv,hl⟩ := exists_lt_of_lt_csSup (show A.Nonempty from ⟨x,hx,ht⟩) hmem.1
  obtain ⟨hf',hi'⟩ := hsub (show v ∈ Ioo l r from ⟨hl,(le_csSup hb' hv).trans_lt hmem.2⟩)
  obtain ⟨y,hy,hfy,hiy⟩ := hv.2
  rcases le_or_gt y c with he|he
  · exact (hi' y ⟨hy,he⟩).not_ge hiy
  have hm' : M c b ≤ M y b := by
    unfold M
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub he.le le_rfl) hb.le)
  have h₁ := (mix hp.1.le le_rfl (by simpa using hp.2) (zero_lt_one.trans hv.1) zero_lt_one).le
  simp only [J,zero_mul,sub_zero] at hf' hfy h₁
  exact hf'.not_ge ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm'
    (zero_lt_one.trans (M_gt hv.1 ha)).le) h₁).trans hfy)

namespace Rows
variable {P : Stationary S Ω} {Q R : S → ℕ} (L : Rows P Q R a b p q) [Fintype Ω]
include L

def exponent (P : Stationary S Ω) (Q : S → ℕ) (n : ℕ) := -((n:ℝ)⁻¹ * log (P.tail Q n))

lemma below (hx : 1 < x) (ht : T a b p q x) (h : r < log x) :
    ∀ᶠ n in atTop, r < exponent P Q n := by
  have hh : ∀ᶠ t : ℝ in 𝓝 1, r < log (x^t) :=
    ((show ContinuousAt (fun t : ℝ => log (x^t)) 1 by
      have hx₀ := zero_lt_one.trans hx
      simp_rw [Real.log_rpow hx₀]; fun_prop)).eventually (lt_mem_nhds (by simpa using h))
  have hl : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
  obtain ⟨t,ht',ht₀,ht₁⟩ := (hl.and (((lt_mem_nhds zero_lt_one).and hh).filter_mono
    nhdsWithin_le_nhds)).exists
  obtain ⟨V,ρ,B,hV,hb⟩ := L.good hx ht ⟨ht₀,ht'⟩
  filter_upwards [P.rate hV (Real.one_lt_rpow hx ht₀) Q hb L.tail_pos
    ((log (x^t)-r)/2) (by linarith)] with n hn
  unfold exponent;linarith

lemma above (hx : 1 < x) (hn : ¬T a b p q x) (h : log x < r) :
    ∀ᶠ n in atTop, exponent P Q n < r := by
  filter_upwards [P.upper_rate hx (L.no_test hx hn)
    ((r-log x)/2) (by linarith)] with n hn'
  unfold exponent;linarith

theorem exact_at (hm : IsGreatest {v : ℝ | 1 < v ∧ T a b p q v} x) :
    Tendsto (exponent P Q) atTop (𝓝 (log x)) := by
  refine tendsto_order.2 ⟨fun _ => L.below hm.1.1 hm.1.2,?_⟩
  intro z hz
  obtain ⟨u,hu,hu'⟩ := exists_between hz
  have hxu := (log_lt_iff_lt_exp (zero_lt_one.trans hm.1.1)).mp hu
  have h₁ := hm.1.1.trans hxu
  exact L.above h₁ (fun h => hxu.not_ge (hm.2 (show exp u ∈
    {v : ℝ | 1 < v ∧ T a b p q v} from ⟨h₁,h⟩))) (by simpa using hu')

theorem criterion (hx : 1 < x) :
    (∃ r, log x ≤ r ∧ Tendsto (exponent P Q) atTop (𝓝 r)) ↔ ∃ t, Test x a b p q t := by
  obtain ⟨ha,hb⟩ := L.arrivals
  obtain ⟨hp,hq⟩ := L.control
  rw [← cast_T hx ha.1 hb.1 ⟨hp.1.le,hp.2⟩]
  constructor
  · rintro ⟨r,hr,hlim⟩
    by_contra hn
    obtain ⟨c,hc,hf,hi⟩ := separate ha.1 hb.1 ⟨hp.1.le,hp.2⟩ ⟨hq.1.le,hq.2⟩ hx hn
    obtain ⟨l,u,hmem,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (margin hx hc hf hi)
    obtain ⟨w,hw,hw'⟩ := exists_between (max_lt hx hmem.1)
    have h₁ := (max_lt_iff.mp hw).1
    have hn' : ¬T a b p q w := by
      intro ht
      obtain ⟨hf',hi'⟩ := hsub (show w ∈ Ioo l u from ⟨(max_lt_iff.mp hw).2,hw'.trans hmem.2⟩)
      obtain ⟨y,hy,hfy,hiy⟩ := ht
      rcases le_or_gt y c with he|he
      · exact (hi' y ⟨hy,he⟩).not_ge hiy
      have hm' : M c b ≤ M y b := by
        unfold M
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub he.le le_rfl) hb.1.le)
      have h₂ := (mix hp.1.le le_rfl (by simpa using hp.2) (zero_lt_one.trans h₁) zero_lt_one).le
      simp only [J,zero_mul,sub_zero] at hf' hfy h₂
      exact hf'.not_ge ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm'
        (zero_lt_one.trans (M_gt h₁ ha.1)).le) h₂).trans hfy)
    obtain ⟨k,hk,hk'⟩ := exists_between ((Real.log_lt_log (zero_lt_one.trans h₁) hw').trans_le hr)
    obtain ⟨n,hn₁,hn₂⟩ := ((L.above h₁ hn' hk).and (hlim.eventually (lt_mem_nhds hk'))).exists
    exact hn₁.not_ge hn₂.le
  intro ht
  obtain ⟨u,hu,hm⟩ := maximum ha.1 hb.1 hp hq hx ht
  exact ⟨log u,log_le_log (zero_lt_one.trans hx) hu,L.exact_at hm⟩

end Rows
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
end
