import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Axis

/-! Equal-load optimization near zero QoS. The exact interior test is
quadratic in y-1. Signs of its discriminant and a witness on a fixed
ray give matching bounds with an explicit quadratic remainder. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc.Small
open Real Set Filter Topology Slot
variable {x y a b p q t w : ℝ}

lemma service (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (hle : p ≤ q)
    (hx : 0 < x) (hy : 0 ≤ y) :
    p*x ≤ (x+y)/4 ∨ p*(1-q)*x + q*(1-p)*y ≤ (x+y)/4 := by
  rcases le_or_gt (p*x) ((x+y)/4) with hh|hh
  · exact Or.inl hh
  right
  rcases le_or_gt (q*(1-p)) (1/4) with he|he
  · have h₁ : p*(1-q) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2),mul_le_mul_of_nonneg_left hle hp.1]
    linarith only [mul_le_mul_of_nonneg_right h₁ hx.le,mul_le_mul_of_nonneg_right he hy]
  linarith only [mul_pos (sub_pos.mpr he) (sub_pos.mpr hh),
    mul_nonneg (mul_nonneg hq.1 (sq_nonneg (2*p-1))) hx.le]

def Φ (x y a : ℝ) := J a a (1/4) (1/4) x y

lemma witness (ha : 0 < a) (hx : 1 < x) (hp : p ∈ Icc (0:ℝ) 1)
    (hq : q ∈ Icc (0:ℝ) 1) (hle : p ≤ q) (ht : ∃ t, Test x a a p q t) :
    ∃ y, 1 ≤ y ∧ Φ x y a ≤ 1 := by
  obtain ⟨y,hy,hf,hi⟩ := (coordinate hx ha ha hp).mp ht
  refine ⟨y,hy,?_⟩
  have hm := mul_pos (zero_lt_one.trans (M_gt hx ha)) (zero_lt_one.trans_le (M_one ha.le hy))
  rcases service hp hq hle (tilt hx).1 (sigma_mono hy).1 with h|h
  · exact (mul_le_mul_of_nonneg_left (by linarith only [h]) hm.le).trans hf
  exact (mul_le_mul_of_nonneg_left (by linarith only [h]) hm.le).trans hi

lemma symmetric (ha : 0 < a) (hx : 1 < x) (h : a ∈ rates x) :
    ∃ y, 1 ≤ y ∧ Φ x y a ≤ 1 := by
  obtain ⟨_,p,q,h⟩ := h
  rcases le_total p q with hle|hle
  · exact witness ha hx h.1 h.2.1 hle h.2.2.1
  exact witness ha hx h.2.1 h.1 hle h.2.2.2

lemma qualify (ha : a ∈ Ioo (0:ℝ) 1) (hx : 1 < x) (hy : y ∈ Icc 1 x)
    (h : Φ x y a ≤ 1) : a ∈ rates x := by
  have hp : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have ht : ∃ t, Test x a a (1/2) (1/2) t := by
    rw [coordinate hx ha.1 ha.1 hp]
    refine ⟨y,hy.1,?_,?_⟩
    · have hs : σ y ≤ σ x := sub_le_sub le_rfl
        (by simpa using one_div_le_one_div_of_le (zero_lt_one.trans_le hy.1) hy.2)
      have hm := mul_pos (zero_lt_one.trans (M_gt hx ha.1))
        (zero_lt_one.trans_le (M_one ha.1.le hy.1))
      exact (mul_le_mul_of_nonneg_left (by linarith only [hs]) hm.le).trans h
    convert h using 1
    unfold Φ J;ring
  exact ⟨ha,_,_,hp,hp,ht,ht⟩

lemma mono (hx : 1 < x) (hy : 1 ≤ y) (ha : 0 < a) (hab : a ≤ b) :
    Φ x y a ≤ Φ x y b := by
  have hm (z : ℝ) (hz : 1 ≤ z) : M z a ≤ M z b :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hz))
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hm x hx.le) (hm y hy)
    (zero_le_one.trans (M_one ha.le hy)) (zero_lt_one.trans (M_gt hx (ha.trans_le hab))).le)
    (mix (by norm_num) (by norm_num) (by norm_num) (zero_lt_one.trans hx)
      (zero_lt_one.trans_le hy)).le

def L : ℝ := (2*√21-7)/16
def k : ℝ := (√21-3)/3
def u (e t : ℝ) := -L+e*t
def load (e t : ℝ) := 1/4+t*u e t
def A (e t : ℝ) := 3*u e t + 2*load e t + load e t^2*(3+2*t)
def B (e t : ℝ) := 4*e+7*u e t+load e t*(2+4*u e t+3*load e t)
def C (e t : ℝ) := 4*e+3*u e t
def b₀ := -1/4-4*L
def c₀ := 3/4-4*L
def D (e t : ℝ) :=
  4*(3/4*C e t+A e t*c₀+t*A e t*C e t)-2*b₀*B e t-t*B e t^2
def W (e t : ℝ) := A e t*k^2+B e t*k+C e t

lemma expansion (ht : 0 < t) (hw : 0 ≤ w) (e : ℝ) :
    4*(1+t)*(1+w)*(Φ (1+t) (1+w) (load e t)-1) =
    (3/4+t*A e t)*w^2+t*(b₀+t*B e t)*w+t^2*(c₀+t*C e t) := by
  unfold Φ J M σ A B C b₀ c₀ load u
  field_simp
  ring

lemma constants : b₀^2 = 3*c₀ ∧ 3/4*k^2+b₀*k+c₀ = 0 := by
  unfold b₀ c₀ L k
  constructor <;> nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]

lemma signs : 0 < D 1 0 ∧ W (-1) 0 < 0 := by
  have hh := sq_sqrt (by norm_num : (0:ℝ) ≤ 21)
  have hl : (4.58:ℝ) < √21 := by nlinarith [sqrt_nonneg (21:ℝ)]
  have hu : √21 < (4.59:ℝ) := by nlinarith
  unfold D W A B C b₀ c₀ load u L k
  constructor <;> ring_nf <;> nlinarith [congrArg (fun x => x * √21) hh]


lemma reject (ht : 0 < t) (hw : 0 ≤ w) (hD : 0 < D 1 t) (hA : 0 < 3/4+t*A 1 t) :
    1 < Φ (1+t) (1+w) (load 1 t) := by
  have h := expansion ht hw 1
  have d : 4*(3/4+t*A 1 t)*(t^2*(c₀+t*C 1 t))-(t*(b₀+t*B 1 t))^2 = t^3 * D 1 t := by
    unfold D
    linear_combination -t^2 * constants.1
  have hp := mul_pos (pow_pos ht 3) hD
  rw [← d] at hp
  have hu : 0 < 4*(3/4+t*A 1 t) * (4*(1+t)*(1+w)*(Φ (1+t) (1+w) (load 1 t)-1)) := by
    rw [h]
    linarith only [hp,sq_nonneg (2*(3/4+t*A 1 t)*w+t*(b₀+t*B 1 t))]
  exact sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_right hu (by positivity)) (by positivity))

lemma accept (ht : 0 < t) (ha : load (-1) t ∈ Ioo (0:ℝ) 1) (hh : W (-1) t < 0) :
    load (-1) t ∈ rates (1+t) := by
  have hsq := sq_sqrt (by norm_num : (0:ℝ) ≤ 21)
  have hk : 0 < k ∧ k ≤ 1 := by unfold k;constructor <;> nlinarith [sqrt_nonneg (21:ℝ)]
  have hx : 1 < 1+t := by linarith
  have hw := mul_pos hk.1 ht
  refine qualify ha hx (y:=1+k*t) ⟨by linarith,by nlinarith [hk.2]⟩ ?_
  have hu : 4*(1+t)*(1+k*t)*(Φ (1+t) (1+k*t) (load (-1) t)-1) = t^3*W (-1) t := by
    rw [expansion ht hw.le]
    unfold W
    linear_combination t^2 * constants.2
  have hl := mul_neg_of_pos_of_neg (pow_pos ht 3) hh
  rw [← hu] at hl
  exact (sub_neg.mp (neg_of_mul_neg_right hl (by positivity))).le

lemma valid (e : ℝ) : ∀ᶠ t in 𝓝 (0:ℝ), load e t ∈ Ioo (0:ℝ) 1 := by
  have hc : ContinuousAt (load e) 0 := by unfold load u;fun_prop
  exact hc.eventually (Ioo_mem_nhds (by norm_num [load]) (by norm_num [load]))

lemma small : ∀ᶠ t : ℝ in 𝓝[>] 0,
    load (-1) t ≤ sSup (rates (1+t)) ∧ sSup (rates (1+t)) ≤ load 1 t := by
  have hd : ContinuousAt (D 1) 0 := by unfold D A B C load u;fun_prop
  have ha : ContinuousAt (fun t => 3/4+t*A 1 t) 0 := by unfold A load u;fun_prop
  have hw : ContinuousAt (W (-1)) 0 := by unfold W A B C load u;fun_prop
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (valid 1),
    mem_nhdsWithin_of_mem_nhds (valid (-1)),
    mem_nhdsWithin_of_mem_nhds (hd.eventually (lt_mem_nhds signs.1)),
    mem_nhdsWithin_of_mem_nhds (ha.eventually (lt_mem_nhds (show 0 < 3/4+0*A 1 0 by norm_num))),
    mem_nhdsWithin_of_mem_nhds (hw.eventually (gt_mem_nhds signs.2))] with t ht h₁ h₂ h₃ h₄ h₅
  change 0 < t at ht
  have hl := accept ht h₂ h₅
  have hx : 1 < 1+t := by linarith
  have hu : load 1 t ∈ upperBounds (rates (1+t)) := by
    intro a h
    by_contra! hn
    obtain ⟨y,hy,hf⟩ := symmetric h.1.1 hx h
    have h' := reject ht (sub_nonneg.mpr hy) h₃ h₄
    rw [show 1+(y-1)=y by ring] at h'
    exact h'.not_ge ((mono hx hy h₁.1 hn.le).trans hf)
  exact ⟨le_csSup ⟨_,hu⟩ hl,csSup_le ⟨_,hl⟩ hu⟩

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Arc.Small
end
