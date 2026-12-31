module
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp

/-! Exact boundary checks for Theorem 1(2) and Proposition 1. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Edge

open Set Real Filter Topology

/-- Both users transmit when busy. User 1 always wins a simultaneous attempt. -/
def priority : TwoUserMprChannel where
  q1_1 := 1
  q2_2 := 1
  q1_12 := 1
  q2_12 := 0
  q12 := 0
  q1_1_le_one := le_rfl
  q2_2_le_one := le_rfl
  q1_12_nonneg := zero_le_one
  q2_12_nonneg := le_rfl
  q1_mono := le_rfl
  q2_mono := zero_le_one
  q12_nonneg := le_rfl
  q12_ge_frechet := by norm_num
  q12_le_q1 := zero_le_one
  q12_le_q2 := le_rfl

def A := bernoulliArrival (1/4) (by norm_num) (by norm_num)

theorem priority_parameters :
    A.IsSteep ∧ A.mean = 1/4 ∧ priority.nu1 1 = 1 ∧ priority.nu2 1 = 1 ∧
    priority.mu1 1 1 = 1 ∧ priority.mu2 1 1 = 0 ∧ priority.mu12 1 1 = 0 ∧
    IsStable2 A.mean A.mean (priority.nu1 1) (priority.nu2 1)
      (priority.mu1 1 1) (priority.mu2 1 1) := by
  refine ⟨bernoulliArrival_steep _ _ _,?_⟩
  norm_num [A,bernoulliArrival,priority,TwoUserMprChannel.mu1,TwoUserMprChannel.mu2,
    TwoUserMprChannel.mu12,TwoUserMprChannel.nu1,TwoUserMprChannel.nu2,IsStable2]

theorem kernel_forms {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    phi12 A A priority 1 1 x y = (3+x)*(3+y)/(16*x) ∧
    phi2 A A priority 1 x y = (3+x)*(3+y)/(16*y) := by
  simp only [phi12,phi12Gen,phi2,phi2Gen,priority,TwoUserMprChannel.mu1,
    TwoUserMprChannel.mu2,TwoUserMprChannel.mu12,TwoUserMprChannel.nu2,
    A,bernoulliArrival_mgf]
  constructor <;> field_simp <;> ring

theorem no_sat_root :
    ∀ x : ℝ, 1 < x → phi12 A A priority 1 1 x 1 < 1 := by
  intro x hx
  rw [(kernel_forms (zero_lt_one.trans hx) one_pos).1, div_lt_iff₀ (by positivity)]
  linarith

theorem y_projection :
    Prod.snd '' GammaBar A A priority 1 1 = Ioo 0 (13:ℝ) := by
  ext y
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,_,hy,_,h⟩,rfl⟩
    change phi12 A A priority 1 1 x y ≤ 1 at h
    change 0 < x at hx
    change 0 < y at hy
    rw [(kernel_forms hx hy).1,div_le_iff₀ (by positivity)] at h
    refine ⟨hy,?_⟩
    change y < 13
    by_contra! ht
    linarith [mul_nonneg hx.le (sub_nonneg.mpr ht)]
  · rintro ⟨hy,ht⟩
    let x := 3*(3+y)/(13-y)
    have hd := sub_pos.mpr ht
    have hx : 0 < x := by unfold x; positivity
    refine ⟨(x,y),⟨hx,WithTop.coe_lt_top _,hy,WithTop.coe_lt_top _,?_⟩,rfl⟩
    change phi12 A A priority 1 1 x y ≤ 1
    rw [(kernel_forms hx hy).1,div_le_iff₀ (by positivity)]
    have h : x*(13-y) = 3*(3+y) := div_mul_cancel₀ _ hd.ne'
    linarith

theorem no_largest_y :
    ¬ ∃ z ∈ GammaBar A A priority 1 1, ∀ w ∈ GammaBar A A priority 1 1, w.2 ≤ z.2 := by
  rintro ⟨z,hz,h⟩
  have hp := mem_image_of_mem Prod.snd hz
  rw [y_projection] at hp
  obtain ⟨t,h1,h2⟩ := exists_between hp.2
  have ht : t ∈ Prod.snd '' GammaBar A A priority 1 1 := by
    rw [y_projection]
    exact ⟨hp.1.trans h1,h2⟩
  obtain ⟨w,hw,rfl⟩ := ht
  exact h1.not_ge (h w hw)

/-- The intersection instead has a finite maximum at the crossing. -/
theorem priority_face2 :
    ((9,9) : ℝ × ℝ) ∈ GammaBar A A priority 1 1 ∩ GammaBar2 A A priority 1 ∧
    ∀ z ∈ GammaBar A A priority 1 1 ∩ GammaBar2 A A priority 1, z.2 ≤ 9 := by
  constructor
  · have h := kernel_forms (by norm_num : (0:ℝ) < 9) (by norm_num : (0:ℝ) < 9)
    constructor <;> refine ⟨by norm_num,WithTop.coe_lt_top _,by norm_num,WithTop.coe_lt_top _,?_⟩
    · change phi12 A A priority 1 1 9 9 ≤ 1
      rw [h.1]; norm_num
    · change phi2 A A priority 1 9 9 ≤ 1
      rw [h.2]; norm_num
  rintro ⟨x,y⟩ ⟨⟨hx,_,hy,_,h⟩,_,_,_,_,k⟩
  change 0 < x at hx
  change 0 < y at hy
  change phi12 A A priority 1 1 x y ≤ 1 at h
  change phi2 A A priority 1 x y ≤ 1 at k
  rw [(kernel_forms hx hy).1,div_le_iff₀ (by positivity)] at h
  rw [(kernel_forms hx hy).2,div_le_iff₀ (by positivity)] at k
  change y ≤ 9
  by_contra! hgt
  have he : 0 < (y-9)*(y-1) := mul_pos (by linarith) (by linarith)
  rcases le_total y x with hxy | hxy
  · linarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 3+y by linarith)]
  · have hx9 : 9 < x := by linarith [mul_pos (show 0 < 3+x by linarith) (sub_pos.mpr hgt)]
    linarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 3+x by linarith),
      mul_pos (sub_pos.mpr hx9) (show 0 < x-1 by linarith)]

/-- Symmetric channel at the equality threshold of Proposition 1. -/
def C : TwoUserMprChannel where
  q1_1 := 3/10
  q2_2 := 3/10
  q1_12 := 1/5
  q2_12 := 1/5
  q12 := 0
  q1_1_le_one := by norm_num
  q2_2_le_one := by norm_num
  q1_12_nonneg := by norm_num
  q2_12_nonneg := by norm_num
  q1_mono := le_of_lt (by norm_num)
  q2_mono := le_of_lt (by norm_num)
  q12_nonneg := le_rfl
  q12_ge_frechet := by norm_num
  q12_le_q1 := by norm_num
  q12_le_q2 := by norm_num

theorem equality_parameters :
    let μ := C.mu1 1 1
    let ν := C.nu1 1
    let r := (C.mu12 1 1 - μ^2)/(2*μ*(1-μ))
    let u := (1+Real.sqrt (2/(1-r)))/(1+r)
    let k := (ν-μ)/μ
    C.mu2 1 1 = μ ∧ C.nu2 1 = ν ∧ μ = 1/5 ∧ ν = 3/10 ∧
    r = -1/8 ∧ r < 1/2 ∧ u = 8/3 ∧ k = 1/2 ∧ k = (1-r*u)/u ∧
    u/2 = 4/3 ∧ (1+k)/(1+2*r*k+k^2) = 4/3 := by
  have hs : Real.sqrt (16/9) = 4/3 :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  norm_num [C,TwoUserMprChannel.mu1,TwoUserMprChannel.mu2,TwoUserMprChannel.mu12,
    TwoUserMprChannel.nu1,TwoUserMprChannel.nu2,hs]

def P (l x y : ℝ) := (1-l+l*x)*(1-l+l*y)*((3*x+1)*y+x)-5*x*y

theorem edge_poly {z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w) :
    let X := 1+2*z+w
    let Y := 1+2*z
    let T := 1+z
    let D := (3*X+1)*Y^2+X*T^2
    0 < (D+X*T^2*(X-1))*(D+X*T*z)*((3*X+1)*Y+X*T)-5*X*Y*D^2 := by
  dsimp only
  convert_to 0 <
    (42*z^3 + 464*z^4 + 2130*z^5 + 5200*z^6 + 7120*z^7 + 5184*z^8 + 1568*z^9)*w^0 +
    (60*z^1 + 653*z^2 + 3104*z^3 + 8493*z^4 + 14694*z^5 + 16252*z^6 + 10632*z^7 + 3136*z^8)*w^1 +
    (25*z^0 + 368*z^1 + 2131*z^2 + 6542*z^3 + 11827*z^4 + 12944*z^5 + 8172*z^6 + 2352*z^7)*w^2 +
    (40*z^0 + 406*z^1 + 1671*z^2 + 3596*z^3 + 4315*z^4 + 2790*z^5 + 784*z^6)*w^3 +
    (16*z^0 + 120*z^1 + 353*z^2 + 508*z^3 + 357*z^4 + 98*z^5)*w^4 using 1
  · ring
  · positivity

theorem edge_pos {l x y : ℝ} (hx : 1 < x) (hy : 1 < y) (hf : (x+1)*y ≤ 2*x)
    (ht : l*((3*x+1)*y^2+x) = x) : 0 < P l x y := by
  have hd : 0 < 2-y := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by linarith) h]
  let z := (y-1)/(2-y)
  have hz : 0 < z := div_pos (sub_pos.mpr hy) hd
  let w := x-(1+2*z)
  have hw : 0 ≤ w := by
    unfold w z
    field_simp
    linarith
  have ex : 1+2*z+w = x := by unfold w; ring
  have ey : (1+2*z)/(1+z) = y := by
    rw [div_eq_iff (by positivity)]
    unfold z
    field_simp
    ring
  have h := edge_poly hz hw
  dsimp only at h
  rw [ex] at h
  rw [← ey] at ht ⊢
  let D := (3*x+1)*(1+2*z)^2+x*(1+z)^2
  have hD : 0 < D := by unfold D; positivity
  have hl : l = x*(1+z)^2/D := by
    rw [eq_div_iff hD.ne']
    unfold D
    field_simp at ht
    linarith only [ht]
  rw [hl]
  unfold P
  have hscale : 0 < (1+z)*D^2 := by positivity
  apply (mul_pos_iff_of_pos_left hscale).mp
  convert h using 1
  field_simp
  ring

variable {l : ℝ} (h0 : 0 < l) (h1 : l < 1/5)
def law (h0 : 0 < l) (h1 : l < 1/5) :=
  bernoulliArrival l h0 (h1.trans (by norm_num))

private theorem mul_nonpos_iff_of_pos_left {a b : ℝ} (ha : 0 < a) :
    a*b ≤ 0 ↔ b ≤ 0 := by
  simpa using (mul_le_mul_iff_right₀ ha : a*b ≤ a*0 ↔ b ≤ 0)

theorem domain {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x,y) ∈ GammaBar (law h0 h1) (law h0 h1) C 1 1 ↔ P l x y ≤ 0 := by
  have he : 5*x*y*(phi12 (law h0 h1) (law h0 h1) C 1 1 x y - 1) = P l x y := by
    simp only [P,phi12,phi12Gen,law,bernoulliArrival_mgf,C,TwoUserMprChannel.mu1,
      TwoUserMprChannel.mu2,TwoUserMprChannel.mu12]
    field_simp
    ring
  rw [← he,mul_nonpos_iff_of_pos_left (by positivity),sub_nonpos]
  exact ⟨fun h => h.2.2.2.2, fun h => ⟨hx,WithTop.coe_lt_top _,hy,WithTop.coe_lt_top _,h⟩⟩

theorem tangency {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : P l x y ≤ 0) (hn : ∀ t : ℝ, 0 < t → 0 ≤ P l x t)
    (hl : l < 1) (hl0 : 0 < l) :
    P l x y = 0 ∧ l*((3*x+1)*y^2+x) = x := by
  have he := le_antisymm hp (hn y hy)
  refine ⟨he,?_⟩
  let m := 1-l+l*x
  have hm : 0 < m := add_pos (sub_pos.mpr hl) (mul_pos hl0 hx)
  let t := Real.sqrt (x*(1-l)/(l*(3*x+1)))
  have ht : 0 < t := by unfold t; have := sub_pos.mpr hl; positivity
  have ht2 : l*(3*x+1)*t^2 = x*(1-l) := by
    have hd := sub_pos.mpr hl
    unfold t
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  have eq : t*P l x y - y*P l x t = m*l*(3*x+1)*t*(y-t)^2 := by
    unfold P m
    linear_combination (1-l+l*x)*(y-t)*ht2
  have heq : y = t := by
    by_contra hne
    have hlt : 0 < m*l*(3*x+1)*t*(y-t)^2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    rw [he] at eq
    linarith only [eq,hlt,mul_nonneg hy.le (hn t ht)]
  rw [heq]
  linarith only [ht2]

theorem excludes_A {x y : ℝ} (hy : 1 < y)
    (hm : (x,y) ∈ GammaBar (law h0 h1) (law h0 h1) C 1 1)
    (hmax : ∀ z ∈ GammaBar (law h0 h1) (law h0 h1) C 1 1, z.1 ≤ x) :
    1 < phi1 (law h0 h1) (law h0 h1) C 1 x y := by
  have hx0 : 0 < x := hm.1
  have hy0 := zero_lt_one.trans hy
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ P l x t := by
    by_contra! h
    have hc : Continuous (fun a => P l a t) := by unfold P; fun_prop
    have hev : ∀ᶠ a in 𝓝[>] x, P l a t < 0 :=
      (hc.continuousWithinAt : ContinuousWithinAt _ (Ioi x) x).eventually (gt_mem_nhds h)
    have hr : ∀ᶠ a in 𝓝[>] x, x < a := self_mem_nhdsWithin
    obtain ⟨a,ha,hxa⟩ := (hev.and hr).exists
    exact hxa.not_ge (hmax (a,t) ((domain h0 h1 (hx0.trans hxa) ht).mpr ha.le))
  obtain ⟨he,het⟩ := tangency hx0 hy0 ((domain h0 h1 hx0 hy0).mp hm) hn
    (h1.trans (by norm_num)) h0
  by_contra! h
  have hM : 0 < (1-l+l*x)*(1-l+l*y) :=
    mul_pos (add_pos (by linarith) (by positivity)) (add_pos (by linarith) (by positivity))
  have hf : (x+1)*y ≤ 2*x := by
    have he' : 10*x*y*(phi1 (law h0 h1) (law h0 h1) C 1 x y - 1) =
        2*P l x y + (1-l+l*x)*(1-l+l*y)*((x+1)*y-2*x) := by
      simp only [phi1,phi1Gen,law,bernoulliArrival_mgf,C,TwoUserMprChannel.nu1,P]
      field_simp
      ring
    by_contra! hg
    linarith only [he',he,mul_pos hM (sub_pos.mpr hg),
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 10*x*y by positivity) (sub_nonpos.mpr h)]
  have hx : 1 < x := by linarith [mul_pos hx0 (sub_pos.mpr hy)]
  exact (edge_pos hx hy hf het).ne' he


theorem bounds {x y : ℝ} (hm : (x,y) ∈ GammaBar (law h0 h1) (law h0 h1) C 1 1) :
    x ∈ Icc (1/10:ℝ) (5/l) ∧ y ∈ Icc (1/10:ℝ) (5/l) := by
  have hx : 0 < x := hm.1
  have hy : 0 < y := hm.2.2.1
  have hp := (domain h0 h1 hx hy).mp hm
  unfold P at hp
  have hM : 1/2 < (1-l+l*x)*(1-l+l*y) := by
    have hn : 4/5 < 1-l+l*x := by linarith [mul_pos h0 hx]
    have hn' : 4/5 < 1-l+l*y := by linarith [mul_pos h0 hy]
    linarith [mul_pos (sub_pos.mpr hn) (sub_pos.mpr hn')]
  have hlo : ((3*x+1)*y+x)/2 < 5*x*y := by
    linarith only [hp,mul_pos (sub_pos.mpr hM) (show 0 < (3*x+1)*y+x by positivity)]
  have hhi : (1-l+l*x)*(1-l+l*y) ≤ 5/3 := by
    by_contra! h
    linarith only [hp,mul_pos (sub_pos.mpr h) (show 0 < (3*x+1)*y+x by positivity),hx,hy]
  have hb (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
      (hm' : (1-l+l*u)*(1-l+l*v) ≤ 5/3) : u ≤ 5/l := by
    rw [le_div_iff₀ h0]
    have hlt : 1/2 < 1-l+l*v := by linarith [mul_pos h0 hv]
    linarith only [hm',mul_pos (show 0 < 1-l+l*u by linarith [mul_pos h0 hu])
      (sub_pos.mpr hlt),h1]
  refine ⟨⟨?_,hb x y hx hy hhi⟩,⟨?_,hb y x hy hx (by rwa [mul_comm])⟩⟩
  · by_contra! h
    linarith [mul_pos hy (sub_pos.mpr h),mul_pos hx hy]
  · by_contra! h
    linarith [mul_pos hx (sub_pos.mpr h),mul_pos hx hy]

theorem compact :
    IsCompact (GammaBar (law h0 h1) (law h0 h1) C 1 1) := by
  let S := Icc (1/10:ℝ) (5/l)
  have he : GammaBar (law h0 h1) (law h0 h1) C 1 1 =
      (S ×ˢ S) ∩ {z : ℝ × ℝ | P l z.1 z.2 ≤ 0} := by
    ext ⟨x,y⟩
    constructor
    · intro hm
      exact ⟨bounds h0 h1 hm,(domain h0 h1 hm.1 hm.2.2.1).mp hm⟩
    · rintro ⟨⟨hx,hy⟩,hp⟩
      exact (domain h0 h1 (lt_of_lt_of_le (by norm_num) hx.1)
        (lt_of_lt_of_le (by norm_num) hy.1)).mpr hp
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (by unfold P; fun_prop) continuous_const)

theorem excludes_A_all :
    IsStable2 l l (C.nu1 1) (C.nu2 1) (C.mu1 1 1) (C.mu2 1 1) ∧ (law h0 h1).IsSteep ∧
    ∃ x y : ℝ, (x,y) ∈ GammaBar (law h0 h1) (law h0 h1) C 1 1 ∧
      (∀ z ∈ GammaBar (law h0 h1) (law h0 h1) C 1 1, z.1 ≤ x) ∧
      1 < y ∧ 1 < phi1 (law h0 h1) (law h0 h1) C 1 x y := by
  refine ⟨?_,bernoulliArrival_steep _ _ _,?_⟩
  · norm_num [IsStable2,C,TwoUserMprChannel.nu1,TwoUserMprChannel.nu2,
      TwoUserMprChannel.mu1,TwoUserMprChannel.mu2,h1]
    linarith
  have ho : ((1,1) : ℝ × ℝ) ∈ GammaBar (law h0 h1) (law h0 h1) C 1 1 := by
    apply (domain h0 h1 one_pos one_pos).mpr
    unfold P
    linarith
  obtain ⟨⟨x,y⟩,hm,hmax⟩ := (compact h0 h1).exists_isMaxOn ⟨_,ho⟩ continuous_fst.continuousOn
  have hx : 1 ≤ x := hmax ho
  have hx0 : 0 < x := hm.1
  have hy0 : 0 < y := hm.2.2.1
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ P l x t := by
    by_contra! h
    have hc : Continuous (fun a => P l a t) := by unfold P; fun_prop
    have hev : ∀ᶠ a in 𝓝[>] x, P l a t < 0 :=
      (hc.continuousWithinAt : ContinuousWithinAt _ (Ioi x) x).eventually (gt_mem_nhds h)
    have hr : ∀ᶠ a in 𝓝[>] x, x < a := self_mem_nhdsWithin
    obtain ⟨a,ha,hxa⟩ := (hev.and hr).exists
    have : a ≤ x := hmax ((domain h0 h1 (hx0.trans hxa) ht).mpr ha.le)
    exact hxa.not_ge this
  obtain ⟨he,het⟩ := tangency hx0 hy0 ((domain h0 h1 hx0 hy0).mp hm) hn
    (h1.trans (by norm_num)) h0
  have hy : 1 < y := by
    by_contra! h
    have hs : y^2 ≤ 1 := by nlinarith
    linarith only [het,hx,mul_pos (sub_pos.mpr h1) (show 0 < 4*x+1 by positivity),
      mul_nonneg (show 0 ≤ l*(3*x+1) by positivity) (sub_nonneg.mpr hs)]
  exact ⟨x,y,hm,fun _ hz => hmax hz,hy,excludes_A h0 h1 hy hm (fun _ hz => hmax hz)⟩


def Q (l x y : ℝ) := (1-l+l*x)*(1-l+l*y)*(7*x+3)-10*x

theorem face {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x,y) ∈ GammaBar1 (law h0 h1) (law h0 h1) C 1 ↔ Q l x y ≤ 0 := by
  have he : 10*x*(phi1 (law h0 h1) (law h0 h1) C 1 x y - 1) = Q l x y := by
    simp only [Q,phi1,phi1Gen,law,bernoulliArrival_mgf,C,TwoUserMprChannel.nu1]
    field_simp
    ring
  rw [← he,mul_nonpos_iff_of_pos_left (by positivity),sub_nonpos]
  exact ⟨fun h => h.2.2.2.2, fun h => ⟨hx,WithTop.coe_lt_top _,hy,WithTop.coe_lt_top _,h⟩⟩

theorem face_swap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x,y) ∈ GammaBar2 (law h0 h1) (law h0 h1) C 1 ↔ Q l y x ≤ 0 := by
  have he : 10*y*(phi2 (law h0 h1) (law h0 h1) C 1 x y - 1) = Q l y x := by
    simp only [Q,phi2,phi2Gen,law,bernoulliArrival_mgf,C,TwoUserMprChannel.nu2]
    field_simp
    ring
  rw [← he,mul_nonpos_iff_of_pos_left (by positivity),sub_nonpos]
  exact ⟨fun h => h.2.2.2.2, fun h => ⟨hx,WithTop.coe_lt_top _,hy,WithTop.coe_lt_top _,h⟩⟩

def K (h0 : 0 < l) (h1 : l < 1/5) := GammaBar (law h0 h1) (law h0 h1) C 1 1
def F (h0 : 0 < l) (h1 : l < 1/5) := K h0 h1 ∩ GammaBar1 (law h0 h1) (law h0 h1) C 1
def G (h0 : 0 < l) (h1 : l < 1/5) := K h0 h1 ∩ GammaBar2 (law h0 h1) (law h0 h1) C 1

theorem F_max :
    ∃ u v : ℝ, (u,v) ∈ F h0 h1 ∧ ∀ z ∈ F h0 h1, z.1 ≤ u := by
  have hs : F h0 h1 = K h0 h1 ∩ {z : ℝ × ℝ | Q l z.1 z.2 ≤ 0} := by
    ext ⟨x,y⟩
    constructor
    · exact fun h => ⟨h.1,(face h0 h1 h.1.1 h.1.2.2.1).mp h.2⟩
    · exact fun h => ⟨h.1,(face h0 h1 h.1.1 h.1.2.2.1).mpr h.2⟩
  have hc : IsCompact (F h0 h1) := by
    rw [hs]
    exact (compact h0 h1).inter_right (isClosed_le (by unfold Q; fun_prop) continuous_const)
  have ho : ((1,1) : ℝ × ℝ) ∈ F h0 h1 := by
    exact ⟨(domain h0 h1 one_pos one_pos).mpr (by unfold P; linarith),
      (face h0 h1 one_pos one_pos).mpr (by unfold Q; linarith)⟩
  obtain ⟨⟨u,v⟩,h,hm⟩ := hc.exists_isMaxOn ⟨_,ho⟩ continuous_fst.continuousOn
  exact ⟨u,v,h,fun _ hz => hm hz⟩

theorem F_binds {u v : ℝ} (hf : (u,v) ∈ F h0 h1)
    (hmax : ∀ z ∈ F h0 h1, z.1 ≤ u) : P l u v = 0 := by
  have hu : 0 < u := hf.1.1
  have hv : 0 < v := hf.1.2.2.1
  refine le_antisymm ((domain h0 h1 hu hv).mp hf.1) ?_
  by_contra! h
  have hq := (face h0 h1 hu hv).mp hf.2
  have hc : Continuous (P l u) := by unfold P; fun_prop
  have hev : ∀ᶠ t in 𝓝[<] v, P l u t < 0 :=
    (hc.continuousWithinAt : ContinuousWithinAt _ (Iio v) v).eventually (gt_mem_nhds h)
  have ht : ∀ᶠ t in 𝓝[<] v, t < v := self_mem_nhdsWithin
  have hl : ∀ᶠ t in 𝓝[<] v, 0 < t := eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hv)
  obtain ⟨t,htp,htv,ht0⟩ := (hev.and (ht.and hl)).exists
  have htq : Q l u t < 0 := by
    unfold Q at hq ⊢
    linarith only [hq,mul_pos (mul_pos (show 0 < 1-l+l*u by linarith [mul_pos h0 hu])
      (mul_pos h0 (sub_pos.mpr htv))) (show 0 < 7*u+3 by positivity)]
  have hcp : Continuous (fun a => P l a t) := by unfold P; fun_prop
  have hcq : Continuous (fun a => Q l a t) := by unfold Q; fun_prop
  have hp' : ∀ᶠ a in 𝓝[>] u, P l a t < 0 :=
    (hcp.continuousWithinAt : ContinuousWithinAt _ (Ioi u) u).eventually (gt_mem_nhds htp)
  have hq' : ∀ᶠ a in 𝓝[>] u, Q l a t < 0 :=
    (hcq.continuousWithinAt : ContinuousWithinAt _ (Ioi u) u).eventually (gt_mem_nhds htq)
  have hr : ∀ᶠ a in 𝓝[>] u, u < a := self_mem_nhdsWithin
  obtain ⟨a,ha,hb,hua⟩ := (hp'.and (hq'.and hr)).exists
  exact hua.not_ge (hmax (a,t) ⟨(domain h0 h1 (hu.trans hua) ht0).mpr ha.le,
    (face h0 h1 (hu.trans hua) ht0).mpr hb.le⟩)

theorem F_order {u v : ℝ} (hf : (u,v) ∈ F h0 h1)
    (hmax : ∀ z ∈ F h0 h1, z.1 ≤ u) :
    v ≤ u ∧ (v,u) ∈ G h0 h1 ∧ ∀ z ∈ G h0 h1, z.2 ≤ u := by
  have hu : 0 < u := hf.1.1
  have hv : 0 < v := hf.1.2.2.1
  have he (a b : ℝ) : P l a b = P l b a := by unfold P; ring
  have hs : (v,u) ∈ K h0 h1 := by
    apply (domain h0 h1 hv hu).mpr
    rw [he]
    exact (domain h0 h1 hu hv).mp hf.1
  have hq := (face h0 h1 hu hv).mp hf.2
  refine ⟨?_,⟨hs,(face_swap h0 h1 hv hu).mpr hq⟩,?_⟩
  · by_contra! h
    have hq' : Q l v u ≤ 0 := by
      have hm : 0 < (1-l+l*u)*(1-l+l*v) :=
        mul_pos (add_pos (by linarith) (by positivity)) (add_pos (by linarith) (by positivity))
      have eq : u*Q l v u = v*Q l u v - 3*((1-l+l*u)*(1-l+l*v))*(v-u) := by unfold Q; ring
      exact (mul_nonpos_iff_of_pos_left hu).mp (by
        linarith only [eq,mul_nonpos_of_nonneg_of_nonpos hv.le hq,mul_pos hm (sub_pos.mpr h)])
    exact h.not_ge (hmax (v,u) ⟨hs,(face h0 h1 hv hu).mpr hq'⟩)
  · rintro ⟨a,b⟩ ⟨hk,hb⟩
    have ha0 : 0 < a := hk.1
    have hb0 : 0 < b := hk.2.2.1
    refine hmax (b,a) ⟨(domain h0 h1 hb0 ha0).mpr ?_,
      (face h0 h1 hb0 ha0).mpr ((face_swap h0 h1 ha0 hb0).mp hb)⟩
    rw [he]
    exact (domain h0 h1 ha0 hb0).mp hk

/-- On the equality surface of Proposition 1 there are symmetric parameters
in Regime B throughout the stable range, including arbitrarily close to μ. -/
theorem regime_B_all :
    ∃ x y u v : ℝ, (x,y) ∈ K h0 h1 ∧ (∀ z ∈ K h0 h1, z.1 ≤ x) ∧
      (u,v) ∈ F h0 h1 ∧ (∀ z ∈ F h0 h1, z.1 ≤ u) ∧
      (v,u) ∈ G h0 h1 ∧ (∀ z ∈ G h0 h1, z.2 ≤ u) ∧
      1 < y ∧ v < y ∧ v ≤ u := by
  obtain ⟨_,_,x,y,hm,hmax,hy,hout⟩ := excludes_A_all h0 h1
  obtain ⟨u,v,hf,hfmax⟩ := F_max h0 h1
  obtain ⟨hvu,hg,hgmax⟩ := F_order h0 h1 hf hfmax
  refine ⟨x,y,u,v,hm,hmax,hf,hfmax,hg,hgmax,hy,?_,hvu⟩
  have hx : 0 < x := hm.1
  have hy0 := zero_lt_one.trans hy
  have hu : 0 < u := hf.1.1
  have hv : 0 < v := hf.1.2.2.1
  have hux : u ≤ x := hmax _ hf.1
  have diff (a b : ℝ) : b*Q l a b - 2*P l a b =
      (1-l+l*a)*(1-l+l*b)*((a+1)*b-2*a) := by unfold P Q; ring
  have hq : 0 < Q l x y := by
    by_contra! h
    exact hout.not_ge ((face h0 h1 hx hy0).mpr h).2.2.2.2
  have hpos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      0 < (1-l+l*a)*(1-l+l*b) :=
    mul_pos (add_pos (by linarith) (by positivity)) (add_pos (by linarith) (by positivity))
  have hxy : 0 < (x+1)*y-2*x := by
    apply (mul_pos_iff_of_pos_left (hpos x y hx hy0)).mp
    rw [← diff]
    linarith only [mul_pos hy0 hq,(domain h0 h1 hx hy0).mp hm]
  have huv : (u+1)*v-2*u ≤ 0 := by
    apply (mul_nonpos_iff_of_pos_left (hpos u v hu hv)).mp
    rw [← diff,F_binds h0 h1 hf hfmax]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hv.le ((face h0 h1 hu hv).mp hf.2)]
  by_contra! h
  have hlt : v < 2 := by
    by_contra! hv2
    linarith [mul_nonneg hu.le (sub_nonneg.mpr hv2)]
  linarith only [hxy,huv,h,mul_nonneg (sub_nonneg.mpr hux) (sub_nonneg.mpr hlt.le),
    mul_nonneg hx.le (sub_nonneg.mpr h)]

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Edge
