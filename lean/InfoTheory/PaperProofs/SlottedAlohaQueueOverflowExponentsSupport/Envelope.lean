import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Probe
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-! The symmetric Bernoulli interior kernel in a=1−1/x, b=1−1/y coordinates.
Its logarithmic supporting-plane inequality, tangency and maximizers. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Probe
open Filter Topology Real Set

def M (l a : ℝ) := 1-l+l/(1-a)
def S (n m a b : ℝ) := 1-m*(a+n*b)
def G (n m l a b : ℝ) := log (M l a)+n*log (M l b)+log (S n m a b)
def T (n m l a b : ℝ) := l*S n m a b - m*(1-b)*(1-(1-l)*b)

structure Params (n m l : ℝ) : Prop where
  hn : 1 ≤ n
  hm : 0 < m
  hmn : m*(n+1) < 1
  hl : 0 < l
  hlm : l < m

variable {n m l a b x y : ℝ}

lemma Params.m1 (h : Params n m l) : m < 1 := by
  linarith [h.hmn,mul_pos h.hm (zero_lt_one.trans_le h.hn)]
lemma Params.l1 (h : Params n m l) : l < 1 := h.hlm.trans h.m1
lemma Params.npos (h : Params n m l) : 0 < n := zero_lt_one.trans_le h.hn

lemma Mpos (hl : 0 < l) (hl' : l < 1) (ha : a < 1) : 0 < M l a :=
  add_pos (sub_pos.mpr hl') (div_pos hl (sub_pos.mpr ha))
lemma Params.Sp (h : Params n m l) (ha : a < 1) (hb : b < 1) : 0 < S n m a b := by
  unfold S
  linarith only [h.hmn,mul_pos h.hm (sub_pos.mpr ha),
    mul_pos (mul_pos h.hm h.npos) (sub_pos.mpr hb)]

/-- Weighted log-sum bound with two terms. -/
lemma lsum {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) :
    x*log (u/x)+y*log (v/y) ≤ (x+y)*(log (u+v)-log (x+y)) := by
  let r := (u+v)/(x+y)
  have hr : 0 < r := by unfold r; positivity
  have hz (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      a*(log (b/a)-log r) ≤ b/r-a := by
    rw [← Real.log_div (by positivity) hr.ne']
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) ha.le) ?_
    apply le_of_eq
    field_simp
  have he : u/r+v/r = x+y := by rw [← add_div]; unfold r; field_simp
  rw [← Real.log_div (by positivity) (by positivity)]
  change _ ≤ (x+y)*log r
  linarith only [hz x u hx hu,hz y v hy hv,he]

lemma M_support (hl : 0 < l) (hl' : l < 1) (ha : a < 1) (hx : x < 1) :
    -(l/(1-a)/M l a)*log ((1-x)/(1-a)) ≤ log (M l x)-log (M l a) := by
  have hp := sub_pos.mpr ha
  have hp' := sub_pos.mpr hx
  have he := lsum (sub_pos.mpr hl') (div_pos hl hp) (sub_pos.mpr hl') (div_pos hl hp')
  rw [div_self (sub_pos.mpr hl').ne',log_one,
    show l/(1-x)/(l/(1-a)) = ((1-x)/(1-a))⁻¹ by field_simp,Real.log_inv] at he
  rw [← neg_div,div_mul_eq_mul_div,div_le_iff₀ (Mpos hl hl' ha)]
  unfold M
  linarith only [he]

lemma S_support (h : Params n m l) (ha : a < 1) (hb : b < 1) (hx : x < 1) (hy : y < 1) :
    m*(1-a)/S n m a b*log ((1-x)/(1-a)) +
    n*(m*(1-b)/S n m a b)*log ((1-y)/(1-b)) ≤ log (S n m x y)-log (S n m a b) := by
  let r := S n m x y/S n m a b
  have hr : 0 < r := div_pos (h.Sp hx hy) (h.Sp ha hb)
  have hz (i j : ℝ) (hi : 0 < i) (hj : 0 < j) :
      i*(log (j/i)-log r) ≤ j/r-i := by
    rw [← Real.log_div (by positivity) hr.ne']
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hi.le) ?_
    apply le_of_eq
    field_simp
  have h₀ := hz 1 1 one_pos one_pos
  rw [div_one,log_one] at h₀
  have h₁ := hz (1-a) (1-x) (sub_pos.mpr ha) (sub_pos.mpr hx)
  have h₂ := hz (1-b) (1-y) (sub_pos.mpr hb) (sub_pos.mpr hy)
  have he : (1-m*(n+1))*(1/r)+m*((1-x)/r)+n*m*((1-y)/r) = S n m a b := by
    rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div,
      show (1-m*(n+1))*1+m*(1-x)+n*m*(1-y) = S n m x y by unfold S; ring]
    unfold r
    field_simp [(h.Sp hx hy).ne',(h.Sp ha hb).ne']
  rw [← Real.log_div (h.Sp hx hy).ne' (h.Sp ha hb).ne',
    div_mul_eq_mul_div,← mul_div_assoc,div_mul_eq_mul_div,← add_div,div_le_iff₀ (h.Sp ha hb)]
  change _ ≤ log r*S n m a b
  unfold S at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr h.hmn.le),
    mul_le_mul_of_nonneg_left h₁ h.hm.le,mul_le_mul_of_nonneg_left h₂ (mul_pos h.npos h.hm).le]

lemma support (h : Params n m l) (ha : a < 1) (hb : b < 1) (hx : x < 1) (hy : y < 1)
    (ht : T n m l a b = 0) :
    G n m l a b + (m*(1-a)/S n m a b - l/(1-a)/M l a)*log ((1-x)/(1-a)) ≤ G n m l x y := by
  have he : m*(1-b)/S n m a b = l/(1-b)/M l b := by
    have hp := sub_pos.mpr hb
    have hm := Mpos h.hl h.l1 hb
    have hs := h.Sp ha hb
    field_simp
    unfold M
    field_simp
    unfold T at ht
    linarith
  have hh := S_support h ha hb hx hy
  rw [he] at hh
  unfold G
  linarith only [hh,M_support h.hl h.l1 ha hx,
    mul_le_mul_of_nonneg_left (M_support h.hl h.l1 hb hy) h.npos.le]

lemma support_pos (h : Params n m l) (ha : a < 1) (hb : b < 1) (hx : x < 1) (hy : y < 1)
    (ht : T n m l a b = 0) (hba : b ≤ a) (hax : a ≤ x) : G n m l a b ≤ G n m l x y := by
  refine le_trans (le_add_of_nonneg_right ?_) (support h ha hb hx hy ht)
  apply mul_nonneg_of_nonpos_of_nonpos
  · apply sub_nonpos.mpr
    have hp := sub_pos.mpr ha
    have hm := Mpos h.hl h.l1 ha
    have hs := h.Sp ha hb
    field_simp
    unfold M
    field_simp
    unfold T at ht
    have he : 0 < 1-(1-l)*b := by
      linarith [mul_pos (sub_pos.mpr h.l1) (sub_pos.mpr hb),h.hl]
    linarith only [ht,mul_nonneg h.hm.le (mul_nonneg (sub_nonneg.mpr hba) he.le),
      mul_nonneg (mul_nonneg h.hm.le (sub_nonneg.mpr h.l1.le)) (mul_nonneg (sub_nonneg.mpr hba) hp.le)]
  · exact Real.log_nonpos (div_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr ha.le))
      ((div_le_one (sub_pos.mpr ha)).mpr (by linarith))


def K (n m l : ℝ) := {p : ℝ × ℝ | p.1 < 1 ∧ p.2 < 1 ∧ G n m l p.1 p.2 ≤ 0}
def Maximal (n m l a b : ℝ) := (a,b) ∈ K n m l ∧ ∀ z ∈ K n m l, z.1 ≤ a

lemma continuous_G (h : Params n m l) (ha : a < 1) (hb : b < 1) :
    ContinuousAt (fun z : ℝ × ℝ => G n m l z.1 z.2) (a,b) := by
  have hc₁ : ContinuousAt (fun z : ℝ × ℝ => M l z.1) (a,b) := by
    unfold M; fun_prop (disch := exact (sub_pos.mpr ha).ne')
  have hc₂ : ContinuousAt (fun z : ℝ × ℝ => M l z.2) (a,b) := by
    unfold M; fun_prop (disch := exact (sub_pos.mpr hb).ne')
  have hc₃ : ContinuousAt (fun z : ℝ × ℝ => S n m z.1 z.2) (a,b) := by unfold S; fun_prop
  have h₁ := hc₁.log (Mpos h.hl h.l1 ha).ne'
  have h₂ := hc₂.log (Mpos h.hl h.l1 hb).ne'
  have h₃ := hc₃.log (h.Sp ha hb).ne'
  exact (h₁.add (continuousAt_const.mul h₂)).add h₃

lemma compact (h : Params n m l) : IsCompact (K n m l) := by
  let C := log (1-l)
  let D := log (1-m*(n+1))
  let F := -(n+1)*C
  let E := -n*C-D
  let u := 1-exp F/m
  let v := 1-l/exp E
  have hv : v < 1 := sub_lt_self _ (div_pos h.hl (exp_pos _))
  have hc : C ≤ 0 := log_nonpos (sub_nonneg.mpr h.l1.le) (by linarith [h.hl])
  have hd : D ≤ 0 := log_nonpos (sub_nonneg.mpr h.hmn.le)
    (sub_le_self _ (mul_nonneg h.hm.le (by linarith [h.hn])))
  have he : 0 ≤ E := by unfold E; linarith [mul_nonpos_of_nonneg_of_nonpos h.npos.le hc]
  let Q := Icc (u,u) (v,v)
  have eq : K n m l = Q ∩ {p | G n m l p.1 p.2 ≤ 0} := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨hx,hy,hg⟩
      change x < 1 at hx
      change y < 1 at hy
      change G n m l x y ≤ 0 at hg
      have hm {a : ℝ} (ha : a < 1) : C ≤ log (M l a) :=
        log_le_log (sub_pos.mpr h.l1) (le_add_of_nonneg_right (div_nonneg h.hl.le (sub_nonneg.mpr ha.le)))
      have hs : D ≤ log (S n m x y) := by
        apply log_le_log (sub_pos.mpr h.hmn)
        unfold S
        linarith [mul_pos h.hm (sub_pos.mpr hx),mul_pos (mul_pos h.hm h.npos) (sub_pos.mpr hy)]
      have hlow : S n m x y ≤ exp F := by
        apply (log_le_iff_le_exp (h.Sp hx hy)).mp
        unfold G at hg; unfold F
        linarith only [hg,hm hx,mul_le_mul_of_nonneg_left (hm hy) h.npos.le]
      have lower (a : ℝ) (ha : m*(1-a) ≤ S n m x y) : u ≤ a := by
        unfold u
        rw [sub_le_comm,le_div_iff₀ h.hm]
        linarith
      have upper (a : ℝ) (ha : a < 1) (hm' : log (M l a) ≤ E) : a ≤ v := by
        have h₁ := (log_le_iff_le_exp (Mpos h.hl h.l1 ha)).mp hm'
        have h₂ : l/(1-a) ≤ exp E := by unfold M at h₁; linarith [h.l1]
        unfold v
        rw [le_sub_comm,div_le_iff₀ (exp_pos _)]
        linarith [(div_le_iff₀ (sub_pos.mpr ha)).mp h₂]
      refine ⟨⟨⟨lower x ?_,lower y ?_⟩,⟨upper x hx ?_,upper y hy ?_⟩⟩,hg⟩
      · unfold S; linarith [h.hmn,mul_pos (mul_pos h.hm h.npos) (sub_pos.mpr hy)]
      · unfold S; linarith [h.hmn,mul_pos h.hm (sub_pos.mpr hx),
          mul_nonneg (mul_nonneg h.hm.le (sub_nonneg.mpr h.hn)) (sub_pos.mpr hy).le]
      · unfold E; unfold G at hg
        linarith [mul_le_mul_of_nonneg_left (hm hy) h.npos.le]
      · unfold G at hg
        apply le_of_mul_le_mul_left _ h.npos
        have h₃ : -C-D ≤ E := by unfold E; linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.hn) hc]
        linarith [hm hx,mul_le_mul_of_nonneg_right h.hn he]
    · rintro ⟨hq,hg⟩
      exact ⟨lt_of_le_of_lt hq.2.1 hv,lt_of_le_of_lt hq.2.2 hv,hg⟩
  rw [eq]
  have ht : ContinuousOn (fun p : ℝ × ℝ => G n m l p.1 p.2) Q := by
    rintro ⟨x,y⟩ hz
    exact (continuous_G h (lt_of_le_of_lt hz.2.1 hv) (lt_of_le_of_lt hz.2.2 hv)).continuousWithinAt
  exact isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le ht continuousOn_const) inter_subset_left

lemma exists_max (h : Params n m l) : ∃ a b, Maximal n m l a b := by
  have ho : ((0,0) : ℝ × ℝ) ∈ K n m l := by
    simp [K,G,M,S]
  obtain ⟨⟨a,b⟩,hm,hmax⟩ := (compact h).exists_isMaxOn ⟨_,ho⟩ continuous_fst.continuousOn
  exact ⟨a,b,hm,fun _ hz => hmax hz⟩

lemma rightmost (h : Params n m l) (hmax : Maximal n m l a b) {x y : ℝ}
    (hx : x < 1) (hy : y < 1) (hg : G n m l x y < 0) : x < a := by
  have hc : ContinuousAt (fun z => G n m l z y) x :=
    (continuous_G h hx hy).comp (f := fun z : ℝ => (z,y)) (x := x) (by fun_prop)
  have hh : ∀ᶠ z in 𝓝[>] x, G n m l z y < 0 :=
    (hc.eventually (gt_mem_nhds hg)).filter_mono nhdsWithin_le_nhds
  have hh' : ∀ᶠ z in 𝓝[>] x, z < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)
  obtain ⟨z,hz,hz',hxz⟩ := (hh.and (hh'.and self_mem_nhdsWithin)).exists
  exact lt_of_lt_of_le hxz (hmax.2 (z,y) ⟨hz',hy,hz.le⟩)

lemma tangent (h : Params n m l) (hmax : Maximal n m l a b) :
    G n m l a b = 0 ∧ T n m l a b = 0 := by
  have ha : a < 1 := hmax.1.1
  have hb : b < 1 := hmax.1.2.1
  have hn (y : ℝ) (hy : y < 1) : 0 ≤ G n m l a y :=
    le_of_not_gt fun h' => (lt_irrefl a) (rightmost h hmax ha hy h')
  have he := le_antisymm hmax.1.2.2 (hn b hb)
  change G n m l a b = 0 at he
  have hd : IsLocalMin (G n m l a) b := by
    filter_upwards [gt_mem_nhds hb] with y hy
    exact he.le.trans (hn y hy)
  have hM : HasDerivAt (M l) (l/(1-b)^2) b := by
    have h' := ((hasDerivAt_id' b).const_sub 1).inv (sub_pos.mpr hb).ne'
    convert (h'.const_mul l).const_add (1-l) using 1
    · funext t; simp [M,div_eq_mul_inv]
    · ring
  have hS : HasDerivAt (S n m a) (-m*n) b := by
    convert ((((hasDerivAt_id' b).const_mul n).const_add a).const_mul m).const_sub 1 using 1
    · rfl
    · ring
  have hm := Mpos h.hl h.l1 hb
  have hs := h.Sp ha hb
  have hg : HasDerivAt (G n m l a) _ b :=
    (((hM.log hm.ne').const_mul n).const_add (log (M l a))).add (hS.log hs.ne')
  have heq := hd.hasDerivAt_eq_zero hg
  have hp := sub_pos.mpr hb
  have hn' := h.npos
  field_simp at heq
  unfold M at heq
  field_simp at heq
  refine ⟨he,?_⟩
  rw [mul_zero] at heq
  have hu := (mul_eq_zero.mp heq).resolve_left hn'.ne'
  unfold T
  linarith only [hu]

lemma test_point (h : Params n m l) : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ G n m l x 0 < 0 := by
  let x := (m-l)/2
  have hx : 0 < x := by unfold x; linarith [h.hlm]
  have hx' : x < 1 := by unfold x; linarith [h.m1,h.hl]
  refine ⟨x,hx,hx',?_⟩
  have he : M l x * S n m x 0 < 1 := by
    have hs : m*(1-l) < 1 := by linarith [h.m1,mul_pos h.hm h.hl]
    have hu : l-m+m*(1-l)*x < 0 := by
      linarith [mul_lt_mul_of_pos_right hs hx,show m-l = 2*x by unfold x; ring]
    unfold M S
    have hxp := sub_pos.mpr hx'
    field_simp
    linarith only [mul_neg_of_neg_of_pos hu hx]
  have hm := Mpos h.hl h.l1 hx'
  have hs := h.Sp hx' zero_lt_one
  have hh := log_neg (mul_pos hm hs) he
  rw [Real.log_mul hm.ne' hs.ne'] at hh
  simpa [G,show M l 0 = 1 by simp [M]] using hh

lemma geometry (h : Params n m l) (hm : Maximal n m l a b) :
    0 < b ∧ b < a ∧ a < 1 ∧ G n m l a b = 0 ∧ T n m l a b = 0 := by
  obtain ⟨x,hx,hx',hg⟩ := test_point h
  have hxa := rightmost h hm hx' zero_lt_one hg
  have ha := hx.trans hxa
  have ha' : a < 1 := hm.1.1
  have hb' : b < 1 := hm.1.2.1
  obtain ⟨he,ht⟩ := tangent h hm
  refine ⟨?_,?_,ha',he,ht⟩
  · by_contra! hb
    unfold T S at ht
    have h₁ : 0 < 2-l*(n+1) := by
      linarith [h.hmn,mul_pos (sub_pos.mpr h.hlm) (show 0 < n+1 by linarith [h.hn])]
    linarith only [ht,h.hlm,mul_nonpos_of_nonneg_of_nonpos (mul_pos h.hm h₁).le hb,
      mul_nonneg (mul_pos h.hm (sub_pos.mpr h.l1)).le (sq_nonneg b),mul_pos (mul_pos h.hl h.hm) ha]
  · by_contra! hba
    have hs := support h ha' hb' hx' zero_lt_one ht
    rw [he,zero_add] at hs
    have hu : 0 ≤ m*(1-a)/S n m a b - l/(1-a)/M l a := by
      apply sub_nonneg.mpr
      have hp := sub_pos.mpr ha'
      have hm' := Mpos h.hl h.l1 ha'
      have hs' := h.Sp ha' hb'
      field_simp
      unfold M
      field_simp
      unfold T at ht
      have hb₀ : 0 < 1-(1-l)*a := by
        linarith [mul_pos (sub_pos.mpr h.l1) hp,h.hl]
      linarith only [ht,mul_nonneg h.hm.le (mul_nonneg (sub_nonneg.mpr hba) hb₀.le),
        mul_nonneg (mul_nonneg h.hm.le (sub_nonneg.mpr h.l1.le))
          (mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hb'.le))]
    have hl := log_nonneg ((one_le_div (sub_pos.mpr ha')).mpr (by linarith : 1-a ≤ 1-x))
    exact hg.not_ge ((mul_nonneg hu hl).trans hs)

lemma line_test {w z : ℝ} (h : Params n m l) (hm : Maximal n m l a b)
    (hw : 0 < w) (hz : 0 < z) (hz' : z < 1) (hwz : w*z < 1)
    (ht : T n m l (w*z) z = 0) (hsmall : l*n+(1-l)*z < 1)
    (hprobe : 2*(1-l)*z < 2-l*(w+n+1)) :
    (G n m l (w*z) z < 0 → l*(w+n)+(1-l)*z < 1 → w*b ≤ a) ∧
    (0 < G n m l (w*z) z → 1 ≤ w → a < w*b) := by
  obtain ⟨hb,hba,ha,he,hb'⟩ := geometry h hm
  have hd : l*m*(a-w*b) = m*(b-z)*(2-l*(w+n+1)-(1-l)*(b+z)) := by
    unfold T S at ht hb'
    linarith only [hb',ht]
  constructor
  · intro hg hl
    have h₀ := rightmost h hm hwz hz' hg
    rcases le_total b z with h'|h'
    · exact (mul_le_mul_of_nonneg_left h' hw.le).trans h₀.le
    have h₁ : 0 < 2-l*(w+n+1)-(1-l)*(b+z) := by
      linarith [mul_pos (sub_pos.mpr h.l1) (sub_pos.mpr (hba.trans ha))]
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right
      ((mul_nonneg (mul_nonneg h.hm.le (sub_nonneg.mpr h')) h₁.le).trans hd.ge)
      (mul_pos h.hl h.hm)
  · intro hg hl
    have h₀ : a < w*z := by
      by_contra! h'
      have hs := support_pos h hwz hz' ha (hba.trans ha) ht
        (le_mul_of_one_le_left hz.le hl) h'
      linarith
    have h₁ : b < z := by
      by_contra! h'
      have hu : 0 < 2-l*(n+1)-(1-l)*(b+z) := by
        linarith [mul_pos (sub_pos.mpr h.l1) (sub_pos.mpr (hba.trans ha))]
      unfold T S at ht hb'
      linarith only [ht,hb',mul_nonneg (mul_nonneg h.hm.le (sub_nonneg.mpr h')) hu.le,
        mul_pos (mul_pos h.hl h.hm) (sub_pos.mpr h₀)]
    by_cases h' : w*b ≤ a
    · have h₂ : 0 < 2-l*(w+n+1)-(1-l)*(b+z) := by
        linarith [mul_pos (sub_pos.mpr h.l1) (sub_pos.mpr h₁)]
      linarith only [hd,mul_nonneg (mul_pos h.hl h.hm).le (sub_nonneg.mpr h'),
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.hm (sub_neg.mpr h₁)) h₂]
    exact lt_of_not_ge h'

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Probe
