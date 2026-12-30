module
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Split
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section

/-! The split branches as real functions, with exact comparisons
obtained by cross multiplication. The gain equals mk+r minus read. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Split

structure Regime where
  k : ℝ
  f : ℝ
  q : ℝ
  t : ℝ
  m : ℝ
  hq : 1 ≤ q
  ht : 0 < t
  htk : t < k
  hf : 0 < f
  hfk : f < k
  hm : q+2 ≤ m

namespace Regime
variable (P : Regime) {x y : ℝ}

def r := P.q*P.k+P.t
def X := P.m-P.q-1
def In (x : ℝ) := x ∈ Set.Icc 0 P.X
def D (x : ℝ) := P.q*(P.r+x*P.k)*(P.k-P.f)+(P.q+x)*(P.m-x)*P.k*P.f
def S (x : ℝ) := P.r+(P.m-x-P.q-1)*P.f
def A (x : ℝ) := P.r+(P.m-x)*(P.k-P.f)*((P.q+x)*P.k*P.r)/P.D x
def B (x : ℝ) := P.r+(P.m-x)*(P.k-P.f)*P.r/P.S x
def C (x : ℝ) := P.r*((P.m-x)*P.k+(P.r+x*P.k)*(P.t-P.f)/P.t)/P.S x
def cut (x : ℝ) := P.q*P.f*(P.k-P.t)-x*P.k*(P.t-P.f)
def act (x : ℝ) := (P.m-x)*P.k*P.t-(P.r+x*P.k)*((P.m-x)*P.f+P.q*(P.k-P.f))
def sc := P.m*P.k*(P.t-P.f)+(P.t-P.k-P.f)*P.r+(P.q+1)*P.k*P.f
def step (x y : ℝ) := P.k*x*y+P.r*(x+y+P.q)-P.m*P.t
def gain (x : ℝ) := splitGain P.r P.k P.f P.q P.t (P.m-x) x

theorem eval (x : ℝ) : P.gain x =
    if P.t ≤ P.f then P.A x else if 0 ≤ P.cut x then max (P.A x) (P.C x) else P.B x := by
  simp only [gain,splitGain,A,B,C,D,S,cut,sub_nonneg]

theorem qp : 0 < P.q := by linarith only [P.hq]
theorem kp : 0 < P.k := P.hf.trans P.hfk
theorem rp : 0 < P.r := add_pos (mul_pos P.qp P.kp) P.ht
theorem kr : P.k < P.r := by
  unfold r; linarith only [P.ht,mul_le_mul_of_nonneg_right P.hq P.kp.le]
theorem x1 : 1 ≤ P.X := by unfold X; linarith only [P.hm]
theorem start : P.In 0 := ⟨le_rfl,zero_le_one.trans P.x1⟩
theorem one : P.In 1 := ⟨zero_le_one,P.x1⟩
theorem finish : P.In P.X := ⟨P.start.2,le_rfl⟩
theorem mp : 0 < P.m := by linarith only [P.hq,P.hm]
theorem np (h : P.In x) : 0 < P.m-x := by
  have := h.2
  unfold X at this
  linarith only [this,P.hq]
theorem dp (h : P.In x) : 0 < P.D x := by
  have := P.np h
  have := h.1
  have := P.kp
  have := P.qp
  have := P.hf
  have := P.rp
  have := sub_pos.mpr P.hfk
  unfold D; positivity
theorem sp (h : P.In x) : 0 < P.S x := by
  have h' := h.2
  unfold X at h'
  exact add_pos_of_pos_of_nonneg P.rp (mul_nonneg (by linarith only [h']) P.hf.le)

theorem a_eq (h : P.In x) :
    (P.A x-P.r)*P.D x = (P.m-x)*(P.k-P.f)*((P.q+x)*P.k*P.r) := by
  rw [A,add_sub_cancel_left,div_mul_cancel₀ _ (P.dp h).ne']

theorem b_eq (h : P.In x) :
    (P.B x-P.r)*P.S x = (P.m-x)*(P.k-P.f)*P.r := by
  rw [B,add_sub_cancel_left,div_mul_cancel₀ _ (P.sp h).ne']

theorem c_eq (h : P.In x) :
    P.C x*P.S x*P.t = P.r*((P.m-x)*P.k*P.t+(P.r+x*P.k)*(P.t-P.f)) := by
  rw [C,div_mul_cancel₀ _ (P.sp h).ne',mul_assoc,add_mul,div_mul_cancel₀ _ P.ht.ne']

set_option maxHeartbeats 600000 in
theorem a_diff (hx : P.In x) (hy : P.In y) :
    (P.A x-P.A y)*(P.D x*P.D y) =
      P.r*P.k*P.q*(P.k-P.f)^2*(y-x)*P.step x y := by
  calc
    _ = ((P.A x-P.r)*P.D x)*P.D y-((P.A y-P.r)*P.D y)*P.D x := by ring
    _ = _ := by rw [P.a_eq hx,P.a_eq hy]; unfold D step r; ring

theorem b_diff (hx : P.In x) (hy : P.In y) :
    (P.B x-P.B y)*(P.S x*P.S y) =
      P.r*(P.k-P.f)*(y-x)*(P.r-(P.q+1)*P.f) := by
  calc
    _ = ((P.B x-P.r)*P.S x)*P.S y-((P.B y-P.r)*P.S y)*P.S x := by ring
    _ = _ := by rw [P.b_eq hx,P.b_eq hy]; unfold S; ring

theorem c_diff (hx : P.In x) (hy : P.In y) :
    (P.C y-P.C x)*(P.S x*P.S y*P.t) = P.r*P.f*(y-x)*P.sc := by
  calc
    _ = (P.C y*P.S y*P.t)*P.S x-(P.C x*P.S x*P.t)*P.S y := by ring
    _ = _ := by rw [P.c_eq hx,P.c_eq hy]; unfold S sc; ring

set_option maxHeartbeats 800000 in
theorem ca (hx : P.In x) :
    (P.C x-P.A x)*(P.S x*P.D x*P.t) = P.r*P.cut x*P.act x := by
  calc
    _ = (P.C x*P.S x*P.t)*P.D x-
        ((P.A x-P.r)*P.D x+P.r*P.D x)*(P.S x*P.t) := by ring
    _ = _ := by rw [P.c_eq hx,P.a_eq hx]; unfold S D act cut r; ring

theorem ab (hx : P.In x) :
    (P.B x-P.A x)*(P.S x*P.D x) = (P.m-x)*(P.k-P.f)*P.r*P.cut x := by
  calc
    _ = ((P.B x-P.r)*P.S x)*P.D x-((P.A x-P.r)*P.D x)*P.S x := by ring
    _ = _ := by rw [P.b_eq hx,P.a_eq hx]; unfold S D cut r; ring

end Regime
end InfoTheory.PaperProofs.MdsConvertibleCodes.Split

/-! At most one switch C to A before the cut, and the B branch
is strictly decreasing in gain thereafter. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Split.Regime

variable (P : Regime) {x y z : ℝ}

theorem step_mono (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) :
    P.step x y < P.step y z := by
  have hy := hx.trans_lt hxy
  unfold step
  linarith only [mul_pos P.rp (sub_pos.mpr (hxy.trans hyz)),
    mul_pos (mul_pos P.kp hy) (sub_pos.mpr (hxy.trans hyz))]

theorem a_le (hx : P.In x) (hy : P.In y) (hxy : x < y) :
    P.A y ≤ P.A x ↔ 0 ≤ P.step x y := by
  have hp := mul_pos (mul_pos (mul_pos (mul_pos P.rp P.kp) P.qp)
    (sq_pos_of_pos (sub_pos.mpr P.hfk))) (sub_pos.mpr hxy)
  rw [← sub_nonneg,← mul_nonneg_iff_of_pos_right (mul_pos (P.dp hx) (P.dp hy)),P.a_diff hx hy,
    mul_nonneg_iff_of_pos_left hp]

theorem a_lt (hx : P.In x) (hy : P.In y) (hxy : x < y) :
    P.A y < P.A x ↔ 0 < P.step x y := by
  have hp := mul_pos (mul_pos (mul_pos (mul_pos P.rp P.kp) P.qp)
    (sq_pos_of_pos (sub_pos.mpr P.hfk))) (sub_pos.mpr hxy)
  rw [← sub_pos,← mul_pos_iff_of_pos_right (mul_pos (P.dp hx) (P.dp hy)),P.a_diff hx hy,
    mul_pos_iff_of_pos_left hp]

theorem a_peak (hx : P.In x) (hy : P.In y) (hz : P.In z) (hxy : x < y) (hyz : y < z)
    (h : P.A y ≤ P.A x) : P.A z < P.A y :=
  (P.a_lt hy hz hyz).mpr (((P.a_le hx hy hxy).mp h).trans_lt (P.step_mono hx.1 hxy hyz))

theorem b_fall (ht : P.f < P.t) (hx : P.In x) (hy : P.In y) (hxy : x < y) :
    P.B y < P.B x := by
  have hp : 0 < P.r-(P.q+1)*P.f := by
    unfold r
    linarith only [mul_pos P.qp (sub_pos.mpr P.hfk),ht]
  rw [← sub_pos,← mul_pos_iff_of_pos_right (mul_pos (P.sp hx) (P.sp hy)),P.b_diff hx hy]
  exact mul_pos (mul_pos (mul_pos P.rp (sub_pos.mpr P.hfk)) (sub_pos.mpr hxy)) hp

theorem active (hx : P.In x) (hy : P.In y) (hxy : x < y) (h : 0 ≤ P.act y) :
    0 < P.act x := by
  apply pos_of_mul_pos_right _ (P.np hy).le
  have e : (P.m-y)*P.act x - (P.m-x)*P.act y =
      (y-x)*(P.k*P.f*(P.m-x)*(P.m-y)+(P.r+P.m*P.k)*P.q*(P.k-P.f)) := by
    unfold act; ring
  have hp : 0 < (P.m-y)*P.act x - (P.m-x)*P.act y := by
    rw [e]
    have := sub_pos.mpr hxy
    have := P.np hx
    have := P.np hy
    have := P.rp
    have := P.mp
    have := P.qp
    have := P.kp
    have := P.hf
    have := sub_pos.mpr P.hfk
    positivity
  linarith only [hp,mul_nonneg (P.np hx).le h]

theorem sc_pos (h : 0 ≤ P.act 0) : 0 < P.sc := by
  have e : P.sc = P.act 0 + P.f*P.X*(P.r-P.k)+P.r*((P.q-1)*P.k+P.t) := by
    unfold sc act X r; ring
  rw [e]
  have := P.hf
  have := P.start.2
  have := P.rp
  have := P.kp
  have := P.ht
  have := sub_pos.mpr P.kr
  have := sub_nonneg.mpr P.hq
  positivity

theorem c_rise (hx : P.In x) (hy : P.In y) (hxy : x < y) (h : 0 < P.act x) :
    P.C x < P.C y := by
  have hh : 0 ≤ P.act 0 := by
    rcases hx.1.eq_or_lt with he|he
    · subst x; exact h.le
    exact (P.active P.start hx he h.le).le
  rw [← sub_pos,← mul_pos_iff_of_pos_right (mul_pos (mul_pos (P.sp hx) (P.sp hy)) P.ht),
    P.c_diff hx hy]
  exact mul_pos (mul_pos (mul_pos P.rp P.hf) (sub_pos.mpr hxy)) (P.sc_pos hh)

theorem ca_sign (hx : P.In x) (hc : 0 ≤ P.cut x) (h : P.A x < P.C x) :
    0 < P.act x := by
  have hh := mul_pos (sub_pos.mpr h) (mul_pos (mul_pos (P.sp hx) (P.dp hx)) P.ht)
  rw [P.ca hx] at hh
  exact pos_of_mul_pos_right hh (mul_nonneg P.rp.le hc)

theorem pre (ht : P.f < P.t) (hc : 0 ≤ P.cut x) :
    P.gain x = max (P.A x) (P.C x) := by rw [P.eval,ite_eq_right ht.not_ge,ite_eq_left hc]

theorem post (ht : P.f < P.t) (hx : P.In x) (hc : P.cut x ≤ 0) :
    P.gain x = P.B x := by
  rcases hc.eq_or_lt with he|he
  · have h₁ := P.ca hx
    have h₂ := P.ab hx
    rw [he,mul_zero,zero_mul] at h₁
    rw [he,mul_zero] at h₂
    have hh := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right
      (mul_pos (mul_pos (P.sp hx) (P.dp hx)) P.ht).ne')
    have hh' := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right (mul_pos (P.sp hx) (P.dp hx)).ne')
    rw [P.pre ht he.ge,hh,hh',max_self]
  rw [P.eval,ite_eq_right ht.not_ge,ite_eq_right he.not_ge]

theorem peak_pre (ht : P.f < P.t) (hx : P.In x) (hy : P.In y) (hz : P.In z)
    (hxy : x < y) (hyz : y < z) (cx : 0 ≤ P.cut x) (cy : 0 ≤ P.cut y)
    (cz : 0 ≤ P.cut z) (h : P.gain y ≤ P.gain x) : P.gain z < P.gain y := by
  rw [P.pre ht cy,P.pre ht cx] at h
  rw [P.pre ht cz,P.pre ht cy]
  have hx' : P.C x ≤ P.A x := le_of_not_gt fun hg =>
    (P.c_rise hx hy hxy (P.ca_sign hx cx hg)).not_ge
      ((le_max_right _ _).trans (h.trans_eq (max_eq_right hg.le)))
  rw [max_eq_left hx'] at h
  have hz' : P.C z ≤ P.A z := by
    by_contra! hg
    have hat := P.active hx hz (hxy.trans hyz) (P.ca_sign hz cz hg).le
    have cx' : 0 < P.cut x := by
      unfold cut at cz ⊢
      linarith only [cz,mul_pos (mul_pos (sub_pos.mpr (hxy.trans hyz)) P.kp)
        (sub_pos.mpr ht)]
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx')
      (mul_pos (mul_pos (P.sp hx) (P.dp hx)) P.ht).le
    rw [P.ca hx] at hh
    exact (mul_pos (mul_pos P.rp cx') hat).not_ge hh
  rw [max_eq_left hz']
  exact lt_max_of_lt_left (P.a_peak hx hy hz hxy hyz ((le_max_left _ _).trans h))

def cutoff := P.q*P.f*(P.k-P.t)/(P.k*(P.t-P.f))

theorem cut_iff (ht : P.f < P.t) : 0 ≤ P.cut x ↔ x ≤ P.cutoff := by
  rw [cutoff,le_div_iff₀ (mul_pos P.kp (sub_pos.mpr ht)),cut,sub_nonneg,mul_assoc]

theorem cut_iff' (ht : P.f < P.t) : P.cut x ≤ 0 ↔ P.cutoff ≤ x := by
  rw [cutoff,div_le_iff₀ (mul_pos P.kp (sub_pos.mpr ht)),cut,sub_nonpos,mul_assoc x]

theorem cutoff_pos (ht : P.f < P.t) : 0 < P.cutoff :=
  div_pos (mul_pos (mul_pos P.qp P.hf) (sub_pos.mpr P.htk)) (mul_pos P.kp (sub_pos.mpr ht))

theorem peak (hx : P.In x) (hy : P.In y) (hz : P.In z)
    (hxy : x < y) (hyz : y < z) (h : P.gain y ≤ P.gain x) : P.gain z < P.gain y := by
  rcases le_or_gt P.t P.f with ht|ht
  · simp only [P.eval,ite_eq_left ht] at h ⊢
    exact P.a_peak hx hy hz hxy hyz h
  have post_fall {u : ℝ} (hu : P.In u) (hcu : P.cutoff ≤ u) (huz : u < z) :
      P.gain z < P.gain u := by
    rw [P.post ht hu ((P.cut_iff' ht).mpr hcu),
      P.post ht hz ((P.cut_iff' ht).mpr (hcu.trans huz.le))]
    exact P.b_fall ht hu hz huz
  rcases le_or_gt P.cutoff y with hy'|hy'
  · exact post_fall hy hy' hyz
  have hp {u : ℝ} := P.peak_pre (z := u) ht hx hy (hxy := hxy)
    (cx := (P.cut_iff ht).mpr (hxy.trans hy').le)
    (cy := (P.cut_iff ht).mpr hy'.le) (h := h)
  rcases le_or_gt z P.cutoff with hz'|hz'
  · exact hp hz hyz ((P.cut_iff ht).mpr hz')
  have hc : P.In P.cutoff := ⟨(P.cutoff_pos ht).le,hz'.le.trans hz.2⟩
  exact (post_fall hc le_rfl hz').trans (hp hc hy' ((P.cut_iff ht).mpr le_rfl))

theorem first_test : (∃ x, P.In x ∧ 1 ≤ x ∧ P.gain 0 < P.gain x) ↔ P.gain 0 < P.gain 1 := by
  refine ⟨?_,fun h => ⟨1,P.one,le_rfl,h⟩⟩
  rintro ⟨x,hx,h,hg⟩
  rcases h.eq_or_lt with rfl|h
  · exact hg
  exact lt_of_not_ge fun hn => hg.not_ge ((P.peak P.start P.one hx zero_lt_one h hn).le.trans hn)

end InfoTheory.PaperProofs.MdsConvertibleCodes.Split.Regime

/-! Closed separation test for the nondegenerate split range. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Split.Regime

variable (P : Regime)

theorem a_first : P.A 0 < P.A 1 ↔ (P.q+1)*P.r < P.m*P.t := by
  rw [← not_le, P.a_le P.start P.one zero_lt_one,not_le]
  unfold step
  constructor <;> intro h <;> linarith only [h]

theorem act_forces (ht : P.f < P.t) (hc : 0 ≤ P.cut 1) (ha : 0 < P.act 0) :
    (P.q+1)*P.r < P.m*P.t := by
  have hs : P.k*P.t-P.f*P.r < P.f*(P.k-P.f) := by
    unfold cut at hc
    unfold r
    linarith only [hc,mul_pos (mul_pos P.qp P.hf) P.ht,
      mul_pos P.hf (sub_pos.mpr ht)]
  unfold act at ha
  have hm : P.q*P.r < P.m*P.f := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr P.hfk).le
    linarith only [mul_lt_mul_of_pos_left hs P.mp,ha]
  have hq : P.k < P.m*P.f+P.q*(P.k-P.f)-P.q*P.k := by
    apply lt_of_sub_pos
    linarith only [hm,mul_le_mul_of_nonneg_right P.hq P.kp.le,
      mul_pos P.qp (sub_pos.mpr ht),show P.r = P.q*P.k+P.t from rfl,
      congrArg (P.q*·) (show P.r = P.q*P.k+P.t from rfl),
      mul_le_mul_of_nonneg_right P.hq (mul_pos P.qp P.kp).le]
  apply lt_of_mul_lt_mul_right _ P.kp.le
  linarith only [ha,mul_lt_mul_of_pos_right hq P.rp]

theorem pre_test (hc : 0 ≤ P.cut 1) :
    P.gain 0 < P.gain 1 ↔ (P.q+1)*P.r < P.m*P.t := by
  rcases le_or_gt P.t P.f with ht|ht
  · simp only [P.eval,ite_eq_left ht]; exact P.a_first
  have h0 : 0 ≤ P.cut 0 := (P.cut_iff ht).mpr (P.cutoff_pos ht).le
  rw [P.pre ht h0,P.pre ht hc]
  by_cases h : 0 < P.act 0
  · have hh := P.act_forces ht hc h
    exact iff_of_true (max_lt (lt_max_of_lt_left (P.a_first.mpr hh))
      (lt_max_of_lt_right (P.c_rise P.start P.one zero_lt_one h))) hh
  have h₁ : P.C 0 ≤ P.A 0 := le_of_not_gt (fun he => h (P.ca_sign P.start h0 he))
  have h₂ : P.C 1 ≤ P.A 1 := le_of_not_gt (fun he => h
    (P.active P.start P.one zero_lt_one (P.ca_sign P.one hc he).le))
  rw [max_eq_left h₁,max_eq_left h₂,P.a_first]

theorem ba_diff :
    (P.B 1-P.A 0)*(P.S 1*P.D 0) =
      P.r*(P.k-P.f)*P.q*(P.m*P.f*(P.k-P.t)-P.r*(P.k-P.f)) := by
  calc
    _ = ((P.B 1-P.r)*P.S 1)*P.D 0-((P.A 0-P.r)*P.D 0)*P.S 1 := by ring
    _ = _ := by rw [P.b_eq P.one,P.a_eq P.start]; unfold S D r; ring

set_option maxHeartbeats 600000 in
theorem bc_diff :
    (P.B 1-P.C 0)*(P.S 1*P.S 0*P.t) =
      P.r*(P.q*P.f*(P.k-P.t)*P.S 1-P.t*(P.k-P.f)*(P.r-(P.q+1)*P.f)) := by
  calc
    _ = ((P.B 1-P.r)*P.S 1+P.r*P.S 1)*(P.S 0*P.t)-(P.C 0*P.S 0*P.t)*P.S 1 := by ring
    _ = _ := by rw [P.b_eq P.one,P.c_eq P.start]; unfold S r; ring

def first := P.r*(P.k-P.f)/(P.f*(P.k-P.t))
def second := P.q+2-P.r/P.f+
  P.t*(P.k-P.f)*(P.r-(P.q+1)*P.f)/(P.q*P.f^2*(P.k-P.t))

theorem ba_test : P.A 0 < P.B 1 ↔ P.first < P.m := by
  rw [← sub_pos,← mul_pos_iff_of_pos_right (mul_pos (P.sp P.one) (P.dp P.start)),
    P.ba_diff,mul_pos_iff_of_pos_left (mul_pos (mul_pos P.rp (sub_pos.mpr P.hfk)) P.qp),
    sub_pos,first,div_lt_iff₀ (mul_pos P.hf (sub_pos.mpr P.htk)),mul_assoc P.m]

theorem bc_test : P.C 0 < P.B 1 ↔ P.second < P.m := by
  rw [← sub_pos,← mul_pos_iff_of_pos_right (mul_pos (mul_pos (P.sp P.one) (P.sp P.start)) P.ht),
    P.bc_diff,mul_pos_iff_of_pos_left P.rp,sub_pos,second,← lt_sub_iff_add_lt',
    div_lt_iff₀ (mul_pos (mul_pos P.qp (sq_pos_of_pos P.hf)) (sub_pos.mpr P.htk))]
  have hh := div_mul_cancel₀ P.r P.hf.ne'
  unfold S
  have h := congrArg (fun z => P.q*P.f*(P.k-P.t)*z) hh
  constructor <;> intro e <;> linarith only [h,e]

theorem post_test (ht : P.f < P.t) (hc : P.cut 1 ≤ 0) :
    P.gain 0 < P.gain 1 ↔ max P.first P.second < P.m := by
  rw [P.pre ht ((P.cut_iff ht).mpr (P.cutoff_pos ht).le),P.post ht P.one hc,max_lt_iff,
    P.ba_test,P.bc_test,max_lt_iff]

theorem five (h : P.gain 0 < P.gain 1) : 4 < P.m := by
  rcases le_or_gt 0 (P.cut 1) with hc|hc
  · apply lt_of_mul_lt_mul_right _ P.ht.le
    linarith only [(P.pre_test hc).mp h,mul_le_mul_of_nonneg_right P.hq P.rp.le,
      P.kr,P.htk,show P.r = P.q*P.k+P.t from rfl,mul_le_mul_of_nonneg_right P.hq P.kp.le]
  have ht : P.f < P.t := by
    by_contra! hh
    unfold cut at hc
    linarith only [hc,mul_nonpos_of_nonneg_of_nonpos P.kp.le (sub_nonpos.mpr hh),
      mul_pos (mul_pos P.qp P.hf) (sub_pos.mpr P.htk)]
  apply lt_of_lt_of_le _ ((le_max_left _ _).trans (((P.post_test ht hc.le).mp h).le))
  unfold first
  rw [lt_div_iff₀ (mul_pos P.hf (sub_pos.mpr P.htk))]
  have hr : P.k+P.f < P.r := by
    unfold r; linarith only [ht,mul_le_mul_of_nonneg_right P.hq P.kp.le]
  have h₁ : (P.k+P.f)*(P.k-P.t) < P.k*(P.k-P.f) := by
    unfold cut at hc
    linarith only [hc,mul_le_mul_of_nonneg_right P.hq (mul_pos P.hf (sub_pos.mpr P.htk)).le]
  apply lt_of_mul_lt_mul_right _ P.kp.le
  linarith only [mul_nonneg (sq_nonneg (P.k-P.f)) (sub_pos.mpr P.htk).le,
    mul_lt_mul_of_pos_right hr (mul_pos P.kp (sub_pos.mpr P.hfk)),
    mul_lt_mul_of_pos_left h₁ (add_pos P.kp P.hf)]

theorem separation :
    P.gain 0 < P.gain 1 ↔
      ((P.t ≤ P.f ∨ (P.f < P.t ∧ 1 ≤ P.cutoff)) ∧ (P.q+1)*P.r/P.t < P.m) ∨
      (P.f < P.t ∧ P.cutoff < 1 ∧ max P.first P.second < P.m) := by
  rw [div_lt_iff₀ P.ht]
  rcases le_or_gt P.t P.f with ht|ht
  · have hc : 0 ≤ P.cut 1 := by
      unfold cut
      linarith only [mul_nonpos_of_nonneg_of_nonpos P.kp.le (sub_nonpos.mpr ht),
        mul_pos (mul_pos P.qp P.hf) (sub_pos.mpr P.htk)]
    simp [P.pre_test hc,ht,ht.not_gt]
  rcases le_or_gt 1 P.cutoff with hh|hh
  · simp [P.pre_test ((P.cut_iff ht).mpr hh),ht,hh,hh.not_gt]
  simp [P.post_test ht ((P.cut_iff' ht).mpr hh.le),ht,ht.not_ge,hh,hh.not_ge]

end InfoTheory.PaperProofs.MdsConvertibleCodes.Split.Regime

/-! Exact continuous center and integer bracketing without derivatives. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes.Split.Regime

variable (P : Regime) {x y : ℝ}

def center := max 0 ((Real.sqrt (P.t*(P.r+P.m*P.k))-P.r)/P.k)

theorem diag (x : ℝ) :
    P.k*P.step x x = (P.r+P.k*x)^2-P.t*(P.r+P.m*P.k) := by
  unfold step r
  ring

theorem center_le (hx : 0 ≤ x) : P.center ≤ x ↔ 0 ≤ P.step x x := by
  have h := add_nonneg P.rp.le (mul_nonneg P.kp.le hx)
  rw [center,max_le_iff,and_iff_right hx,div_le_iff₀ P.kp,sub_le_iff_le_add,mul_comm x,
    add_comm _ P.r,Real.sqrt_le_iff,and_iff_right h,
    ← mul_nonneg_iff_of_pos_left P.kp,P.diag,sub_nonneg]

theorem le_center (hx : 0 < x) : x ≤ P.center ↔ P.step x x ≤ 0 := by
  have h := add_nonneg P.rp.le (mul_nonneg P.kp.le hx.le)
  have ht := mul_pos P.ht (add_pos P.rp (mul_pos P.mp P.kp))
  rw [center,le_max_iff,or_iff_right hx.not_ge,le_div_iff₀ P.kp,le_sub_iff_add_le,mul_comm x,
    add_comm _ P.r,Real.le_sqrt h ht.le]
  conv_rhs => rw [← mul_le_mul_iff_right₀ P.kp,P.diag,mul_zero,sub_nonpos]

theorem center_mem : P.In P.center := by
  refine ⟨le_max_left _ _,(P.center_le P.start.2).mpr ?_⟩
  apply nonneg_of_mul_nonneg_right _ P.kp
  rw [P.diag]
  have e : (P.r+P.k*P.X)^2-P.t*(P.r+P.m*P.k) =
      (P.m-1)^2*P.k^2+(P.m-P.q-2)*P.k*P.t := by unfold X r; ring
  rw [e]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by linarith only [P.hm]) P.kp.le) P.ht.le)

theorem center_zero : P.center = 0 ↔ P.m*P.t ≤ P.q*P.r := by
  rw [le_antisymm_iff,and_iff_left P.center_mem.1,P.center_le le_rfl]
  unfold step
  constructor <;> intro h <;> linarith only [h]

theorem rise (hx : P.In x) (hy : P.In y) (hxy : x < y) (h : y ≤ P.center) :
    P.A x < P.A y := by
  have hy' := hx.1.trans_lt hxy
  rw [← not_le,P.a_le hx hy hxy,not_le]
  have he := (P.le_center hy').mp h
  unfold step at he ⊢
  linarith only [he,mul_pos P.rp (sub_pos.mpr hxy),
    mul_pos (mul_pos P.kp hy') (sub_pos.mpr hxy)]

theorem fall (hx : P.In x) (hy : P.In y) (hxy : x < y) (h : P.center ≤ x) :
    P.A y < P.A x := by
  rw [P.a_lt hx hy hxy]
  have he := (P.center_le hx.1).mp h
  unfold step at he ⊢
  linarith only [he,mul_pos P.rp (sub_pos.mpr hxy),
    mul_nonneg (mul_nonneg P.kp.le hx.1) (sub_pos.mpr hxy).le]

theorem unique (hx : P.In x) (hne : x ≠ P.center) : P.A x < P.A P.center := by
  rcases hne.lt_or_gt with h|h
  · exact P.rise hx P.center_mem h le_rfl
  exact P.fall P.center_mem hx h le_rfl

/-- Uniform square-root growth with explicit constants. -/
theorem growth (h : 4*P.r^2 ≤ P.m*P.t*P.k) :
    P.m*P.t/(4*P.k) ≤ P.center^2 ∧ P.center^2 ≤ P.m*P.t/P.k := by
  have hc := P.center_mem.1
  constructor
  · have hh := mul_nonneg P.kp.le ((P.center_le hc).mp le_rfl)
    rw [P.diag] at hh
    rw [div_le_iff₀ (mul_pos (by norm_num) P.kp)]
    apply le_of_mul_le_mul_right _ P.kp
    linarith only [h,hh,sq_nonneg (P.r-P.k*P.center),mul_pos P.ht P.rp]
  rcases hc.eq_or_lt with he|he
  · rw [← he,zero_pow (by decide : 2 ≠ 0)]
    exact div_nonneg (mul_pos P.mp P.ht).le P.kp.le
  have hh := mul_nonpos_of_nonneg_of_nonpos P.kp.le ((P.le_center he).mp le_rfl)
  rw [P.diag] at hh
  rw [le_div_iff₀ P.kp]
  apply le_of_mul_le_mul_right _ P.kp
  linarith only [hh,mul_pos P.rp (sub_pos.mpr (P.htk.trans P.kr)),
    mul_pos (mul_pos P.kp P.rp) he]

end InfoTheory.PaperProofs.MdsConvertibleCodes.Split.Regime
