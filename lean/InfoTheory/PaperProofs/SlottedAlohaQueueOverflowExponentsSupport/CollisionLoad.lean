import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.WorstQueue

/-! Every positive target forces strict load inequalities. Jensen's
inequality treats all face and interior tests uniformly. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
open Set Real Filter Topology
variable {x y a b p q r s t : ℝ}

lemma logM (ha : a ∈ Ioo (0:ℝ) 1) (hx : 1 < x) :
    a * log x < log (M x a) := by
  have hh := strictConcaveOn_log_Ioi.2 (mem_Ioi.mpr zero_lt_one)
    (mem_Ioi.mpr (zero_lt_one.trans hx)) hx.ne (sub_pos.mpr ha.2) ha.1 (by ring)
  simp only [smul_eq_mul,log_one,mul_zero,zero_add,mul_one] at hh
  convert hh using 2
  unfold M;ring

lemma logMix (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s ≤ 1)
    (hx : 0 < x) (hy : 0 < y) :
    -(r*log x+s*log y) ≤ log (1-r*σ x-s*σ y) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t:=Finset.univ)
    (w:= ![1-r-s,r,s]) (p:= ![1,x⁻¹,y⁻¹])
    (by intro i _;fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_succ])
    (by intro i _;fin_cases i <;> simp <;> positivity)
  simp [Fin.sum_univ_succ,smul_eq_mul,log_inv] at h
  rw [← sub_le_iff_le_add] at h
  unfold σ
  convert h using 1
  · ring
  · congr 1;ring

lemma drift_sign (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s ≤ 1) (hx : 1 < x) (hy : 1 ≤ y)
    (hf : J a b r s x y ≤ 1) :
    a*log x + b*log y < r*log x + s*log y := by
  have hx₀ := zero_lt_one.trans hx
  have hy₀ := zero_lt_one.trans_le hy
  have hu := zero_lt_one.trans (M_gt hx ha.1)
  have hv := zero_lt_one.trans_le (M_one hb.1.le hy)
  have hw := mix hr hs hrs hx₀ hy₀
  have he := log_nonpos (mul_pos (mul_pos hu hv) hw).le hf
  rw [log_mul (mul_pos hu hv).ne' hw.ne',log_mul hu.ne' hv.ne'] at he
  have h₁ : b*log y ≤ log (M y b) := by
    rcases hy.eq_or_lt with h|h
    · simp [← h,M]
    exact (logM hb h).le
  linarith only [he,h₁,logM ha hx,logMix hr hs hrs hx₀ hy₀]

lemma loads (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (hx : 1 < x)
    (ht : ∃ t, Test x a b p q t) :
    (a < p*(1-q) ∨ b < q*(1-p)) ∧
    (b < q*(1-p) → a < p-(p-p*(1-q))*(b/(q*(1-p)))) := by
  obtain ⟨y,hy,hf,hi⟩ := (coordinate hx ha.1 hb.1 hp).mp ht
  obtain ⟨hr,hs,hrs⟩ := probs hp hq
  have hm := drift_sign ha hb hr hs hrs hx hy hi
  have hn := drift_sign ha hb hp.1 (s:=0) le_rfl (by simpa using hp.2) hx hy
    (by simpa [J] using hf)
  constructor
  · by_contra! h
    exact hm.not_ge (add_le_add (mul_le_mul_of_nonneg_right h.1 (log_pos hx).le)
      (mul_le_mul_of_nonneg_right h.2 (log_nonneg hy)))
  intro hh
  rw [lt_sub_comm,← mul_div_assoc,div_lt_iff₀ (hb.1.trans hh)]
  apply lt_of_mul_lt_mul_right _ (log_pos hx).le
  linarith only [mul_lt_mul_of_pos_left hm hb.1,mul_lt_mul_of_pos_left hn (sub_pos.mpr hh)]

theorem strict_load (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hx : 1 < x) (h : OK x a b p q) :
    IsStable2 a b p q (p*(1-q)) (q*(1-p)) := by
  have h₁ := loads ha hb h.1 h.2.1 hx h.2.2.1
  have h₂ := loads hb ha h.2.1 h.1 hx h.2.2.2
  rcases h₁.1 with h|h
  · exact Or.inr ⟨ha.1.trans h,h,h₂.2 h⟩
  exact Or.inl ⟨hb.1.trans h,h,h₁.2 h⟩

lemma quarter (ha : 0 < a) (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hs : IsStable2 a a p q (p*(1-q)) (q*(1-p))) : a < 1/4 := by
  have h {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
      (h₁ : 0 < q*(1-p))
      (h₂ : a < p-(p-p*(1-q))*(a/(q*(1-p)))) : a < 1/4 := by
    have hq₀ := pos_of_mul_pos_left h₁ (sub_nonneg.mpr hp.2)
    rw [lt_sub_comm,← mul_div_assoc,div_lt_iff₀ h₁] at h₂
    have h₃ : a < p*(1-p) := by
      exact lt_of_mul_lt_mul_left (a:=q) (by linarith only [h₂]) hq₀.le
    nlinarith only [h₃,sq_nonneg (p-1/2)]
  rcases hs with h'|h'
  · exact h hp hq h'.1 h'.2.2
  exact h hq hp h'.1 h'.2.2

namespace Slot
open Inputs

def eligible (a b p q : ℝ) := p ∈ Ioc (0:ℝ) 1 ∧ q ∈ Ioc (0:ℝ) 1 ∧
  IsStable2 a b p q (p*(1-q)) (q*(1-p))

def tail (L : Law a b p q) (n : ℕ) := ∑' u, if n ≤ worst u then L.mass u else 0

def Target (a b p q d : ℝ) := eligible a b p q ∧ ∃ L : Law a b p q,
  (∀ᶠ n : ℕ in atTop, tail L n = 0) ∨
  ∃ r, d ≤ r ∧ Tendsto (fun n : ℕ => -((n:ℝ)⁻¹ * log (tail L n))) atTop (𝓝 r)

def Ceff (d : ℝ) := {u : ℝ × ℝ | u.1 ∈ Ico (0:ℝ) 1 ∧ u.2 ∈ Ico (0:ℝ) 1 ∧
  ∀ c ∈ Ioo 0 d, ∃ p q, Target u.1 u.2 p q c}

lemma achieved (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) {d : ℝ}
    (h : Target a b p q d) :
    ∃ (H : Inputs a b p q) (L : Law a b p q), achieves (H.kernel L) d := by
  obtain ⟨⟨hp,hq,_⟩,L,hL⟩ := h
  let H : Inputs a b p q := ⟨ha,hb,hp,hq⟩
  refine ⟨H,L,?_⟩
  rcases hL with ht|ht
  · obtain ⟨n,hn⟩ := ht.exists
    have h₀ : 0 < tail L n := ((H.left L).tail_pos n).trans_le
      ((le_max_left _ _).trans (H.tails L n).1)
    exact False.elim (h₀.ne' hn)
  exact ht

lemma realized (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) {d : ℝ}
    (hd : 0 < d) (h : supports (exp d) a b p q) : Target a b p q d := by
  obtain ⟨H,L,hL⟩ := h
  have hs := strict_load ha hb (one_lt_exp_iff.mpr hd)
    ((H.criterion L (one_lt_exp_iff.mpr hd)).mp hL)
  have ht := H.joint L hL
  rw [log_exp] at ht
  exact ⟨⟨H.hp,H.hq,hs⟩,L,Or.inr ht⟩

lemma attained (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) {d : ℝ}
    (hd : 0 < d) :
    (a,b) ∈ Ceff d ↔ ∃ p q, supports (exp d) a b p q := by
  constructor
  · intro h
    apply (attainment hd ha hb).mp
    intro c hc
    obtain ⟨p,q,ht⟩ := h.2.2 c hc
    exact ⟨p,q,achieved ha hb ht⟩
  rintro ⟨p,q,ht⟩
  obtain ⟨he,L,hL⟩ := realized ha hb hd ht
  refine ⟨⟨ha.1.le,ha.2⟩,⟨hb.1.le,hb.2⟩,fun c hc => ⟨p,q,he,L,?_⟩⟩
  exact hL.imp_right fun ⟨r,hr,he⟩ => ⟨r,hc.2.le.trans hr,he⟩

end Slot
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc
end
