import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Ray
import Mathlib.Analysis.Convex.Mul

/-! Compact attainment, strict first-coordinate convexity and the two
branches of the second-coordinate optimum in Theorem 1(2). -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Taper
open Real Filter Topology Set

structure Stable (A B : ArrivalLaw) (μ ν : ℝ) : Prop where
  first : A.IsSteep
  second : B.IsSteep
  service : μ ∈ Ioc (0:ℝ) 1
  solo : ν ∈ Ioc (0:ℝ) 1
  load : A.mean < μ
  stability : A.mean/μ + B.mean/ν < 1
  nontrivial : μ < 1 ∨ A.batch

def Point (A B : ArrivalLaw) (μ x y : ℝ) :=
  0 < x ∧ ↑x < A.radius ∧ 0 < y ∧ ↑y < B.radius ∧ H₁ A B μ x y ≤ 1

def Max (A B : ArrivalLaw) (μ ν x y : ℝ) :=
  Point A B μ x y ∧ H₂ A B ν x y ≤ 1 ∧
    ∀ u v, Point A B μ u v → H₂ A B ν u v ≤ 1 → v ≤ y
def TopPoint (A B : ArrivalLaw) (μ x y : ℝ) :=
  Point A B μ x y ∧ ∀ u v, Point A B μ u v → v ≤ y

def Cross (A B : ArrivalLaw) (μ ν x y : ℝ) :=
  1 < x ∧ ↑x < A.radius ∧ 1 < y ∧ ↑y < B.radius ∧
    H₁ A B μ x y = 1 ∧ H₂ A B ν x y = 1

variable {A B : ArrivalLaw} {x y z w μ ν a b : ℝ}

lemma tilt_limit (A : ArrivalLaw) (ha : 0 < a) :
    (∀ᶠ t in 𝓝[>] (0:ℝ), 1 < X a t ∧ ↑(X a t) < A.radius) ∧
    Tendsto (fun t => A.score a (X a t)) (𝓝[>] 0) (𝓝 A.mean) ∧
    Tendsto (fun t => A.mgf (X a t)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨r,⟨hr,_⟩,hr'⟩ := A.room A.one_lt_radius (by norm_num : (1:ℝ)<2)
  have hc : Tendsto (X a) (𝓝[>] 0) (𝓝 1) := by
    simpa [show X a 0 = 1 by simp [X]] using
      (X_cont ha ha).continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < X a t ∧ X a t ≤ r := by
    have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < a := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)
    filter_upwards [self_mem_nhdsWithin,h₁,hc.eventually (gt_mem_nhds hr)] with t ht h₁ h₂
    exact ⟨X_gt ha ⟨ht,h₁⟩,h₂.le⟩
  have hn : Tendsto (X a) (𝓝[>] 0) (𝓝[Icc 1 r] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc,ht.mono (fun _ h => ⟨h.1.le,h.2⟩)⟩
  have hs := ((A.slope_continuous hr.le hr') 1 (left_mem_Icc.mpr hr.le)).tendsto.comp hn
  have hm := ((A.mgf_cont hr.le hr') 1 (left_mem_Icc.mpr hr.le)).tendsto.comp hn
  refine ⟨ht.mono (fun t h => ⟨h.1,(WithTop.coe_le_coe.mpr h.2).trans_lt hr'⟩),?_,?_⟩
  · simpa [Function.comp_def,ArrivalLaw.score,A.slope_one] using
      hs.mul ((hc.mul_const (1-a)).add_const a)
  simpa [A.mgf_one,Function.comp_def] using hm

lemma Stable.seed (h : Stable A B μ ν) :
    ∃ x y : ℝ, 1 < x ∧ ↑x < A.radius ∧ 1 < y ∧ ↑y < B.radius ∧
      H₁ A B μ x y < 1 ∧ H₂ A B ν x y < 1 := by
  obtain ⟨hx,ha,hm⟩ := tilt_limit A h.service.1
  obtain ⟨hy,hb,_⟩ := tilt_limit B h.solo.1
  have ht := (ha.div_const μ).add (hm.mul (hb.div_const ν))
  rw [one_mul] at ht
  obtain ⟨t,⟨hx₁,hxr⟩,⟨hy₁,hyr⟩,ht'⟩ :=
    (hx.and (hy.and (ht.eventually (gt_mem_nhds h.stability)))).exists
  have he := (D_X h.service.1 t).trans (D_X h.solo.1 t).symm
  have hh := residual h.service.1 h.solo.1 hx₁ hxr hy₁ hyr he
  have hi := sub_neg.mp (hh.trans_lt (mul_neg_of_pos_of_neg (D_range h.service.1 hx₁).1
    (sub_neg.mpr ht')))
  exact ⟨_,_,hx₁,hxr,hy₁,hyr,hi,(H_eq A B he).symm.trans_lt hi⟩

lemma Stable.saturation (h : Stable A B μ ν) :
    ∃ r : ℝ, 1 < r ∧ ↑r < A.radius ∧ J A μ r = 1 ∧
      ∀ x, r ≤ x → ↑x < A.radius → 1 ≤ J A μ x := by
  obtain ⟨r,hr,hs,he⟩ : ∃ r : ℝ, 1 < r ∧ ↑r < A.radius ∧
      A.mgf r*(1-μ*(1-r⁻¹)) = 1 := by
    rcases h.nontrivial with hm|hb
    · obtain ⟨r,hr,hs,he,_⟩ := A.service_root h.first h.load hm
      exact ⟨_,hr,hs,he⟩
    rcases h.service.2.lt_or_eq with hm|he
    · obtain ⟨r,hr,hs,he,_⟩ := A.service_root h.first h.load hm
      exact ⟨_,hr,hs,he⟩
    rw [he]; exact A.service_root_one h.first (h.load.trans_eq he) hb
  have hj : J A μ r = 1 := by rw [J,success_eq,D,he]
  refine ⟨r,hr,hs,hj,?_⟩
  intro x hx hxr
  rcases hx.eq_or_lt with rfl|hlt
  · exact hj.ge
  have ha := A.score_identity μ hr hs
  rw [he,sub_self,zero_mul] at ha
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right (sub_pos.mpr hr).ne')
  have hc := A.score_strict_cases h.service.2 h.nontrivial hr.le hlt hxr
  have hx' := hr.trans hlt
  have hd := mul_pos (sub_pos.mpr (hb.symm.trans_lt hc)) (sub_pos.mpr hx')
  rw [A.score_identity μ hx' hxr] at hd
  rw [J,success_eq,D]
  exact (sub_pos.mp (pos_of_mul_pos_left hd (zero_le_one.trans hx'.le))).le

lemma mgf_linear (A : ArrivalLaw) {x : ℝ} (hx : 0 ≤ x) (hxR : (↑x : WithTop ℝ) < A.radius) :
    1 - A.mean + A.mean * x ≤ A.mgf x := by
  have hs_mgf := A.summable_mgf x (by linarith) hxR
  have hs_p : Summable A.pmf := by
    have := A.summable_mgf 1 (by norm_num) A.one_lt_radius
    simpa using this
  have hs_k : Summable (fun k : ℕ => (k : ℝ) * A.pmf k) := by
    have := A.summable_mgfDeriv 1 (by norm_num) A.one_lt_radius
    simpa using this
  have hlin : ∀ k : ℕ, A.pmf k + (k : ℝ) * A.pmf k * (x - 1) ≤ A.pmf k * x ^ k := by
    intro k
    have hpow : 1 + (k : ℝ) * (x - 1) ≤ x ^ k := by
      induction k with
      | zero => simp
      | succ m ih =>
        push_cast
        have hx_nn : 0 ≤ x := by linarith
        have h1 : x ^ (m + 1) = x ^ m * x := pow_succ x m
        have h2 : (1 + (m : ℝ) * (x - 1)) * x ≤ x ^ m * x := mul_le_mul_of_nonneg_right ih hx_nn
        have h3 : 0 ≤ (m : ℝ) * (x - 1) ^ 2 := by positivity
        nlinarith
    have hmul := mul_le_mul_of_nonneg_left hpow (A.pmf_nonneg k)
    linarith
  have hs_lhs : Summable (fun k : ℕ => A.pmf k + (k : ℝ) * A.pmf k * (x - 1)) :=
    hs_p.add (hs_k.mul_right (x - 1))
  have htsum : ∑' k : ℕ, (A.pmf k + (k : ℝ) * A.pmf k * (x - 1)) ≤ A.mgf x :=
    Summable.tsum_le_tsum hlin hs_lhs hs_mgf
  rw [Summable.tsum_add hs_p (hs_k.mul_right (x - 1)), tsum_mul_right, A.pmf_tsum_one, A.mean_eq] at htsum
  linarith

lemma Stable.point_gt (h : Stable A B μ ν) (hp : Point A B μ x y) (hy : 1 < y) :
    1 < x := by
  obtain ⟨hx,hr,_,hs,hi⟩ := hp
  have hm := success_pos ⟨h.service.1.le,h.service.2⟩ hx
  have hv := mul_pos (A.mgf_pos hx hr) hm
  have hj : J A μ x < 1 := by
    unfold H₁ at hi; rw [mul_right_comm] at hi
    exact (lt_mul_of_one_lt_right hv (B.mgf_gt_one hy hs)).trans_le hi
  by_contra! hx'
  have hlin := mul_le_mul_of_nonneg_right (mgf_linear A hx.le hr) hm.le
  have hu : (1-A.mean+A.mean*x)*success μ x*x =
      x + (1-x)*(μ-A.mean) + A.mean*(1-μ)*(1-x)^2 := by
    unfold success;field_simp;ring
  have hq := mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr h.load.le)
  have hk := mul_nonneg (mul_nonneg A.mean_pos.le (sub_nonneg.mpr h.service.2)) (sq_nonneg (1-x))
  linarith only [hu,hq,hk,mul_lt_mul_of_pos_right (hlin.trans_lt hj) hx]

lemma Stable.box (h : Stable A B μ ν) :
    ∃ r s : ℝ, 1 < r ∧ ↑r < A.radius ∧ 1 < s ∧ ↑s < B.radius ∧
      ∀ x y, Point A B μ x y → 1 < y → x ∈ Icc 1 r ∧ y ∈ Icc 1 s := by
  obtain ⟨r,hr,hr',_,hh⟩ := h.saturation
  obtain ⟨s,hs,hs',hB⟩ := B.steep_large h.second r
  refine ⟨r,s,hr,hr',hs,hs',?_⟩
  intro x y hp hy
  have hx := h.point_gt hp hy
  obtain ⟨hx₀,hxr,_,hyr,hi⟩ := hp
  unfold H₁ at hi; rw [mul_right_comm] at hi
  have hxr' : x < r := by
    by_contra! he
    exact (one_lt_mul_of_le_of_lt (hh x he hxr) (B.mgf_gt_one hy hyr)).not_ge hi
  refine ⟨⟨hx.le,hxr'.le⟩,hy.le,?_⟩
  by_contra! hy'
  have hxy := (hxr'.trans hB).trans (B.mgf_strictMono (zero_lt_one.trans hs) hy' hyr)
  have hn : x⁻¹ ≤ success μ x := by
    unfold success
    nlinarith [mul_nonneg (sub_nonneg.mpr h.service.2) (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hx).le)]
  have h₀ := mul_le_mul (A.mgf_gt_one hx hxr).le hn (inv_pos.mpr hx₀).le (A.mgf_pos hx₀ hxr).le
  rw [one_mul] at h₀
  have h₂ : 1 < x⁻¹ * B.mgf y := (one_lt_inv_mul₀ hx₀).mpr hxy
  exact h₂.not_ge ((mul_le_mul_of_nonneg_right h₀ (B.mgf_pos (zero_lt_one.trans hy) hyr).le).trans hi)

lemma compact_box (hx : 1 < x) (hr : ↑x < A.radius) (hy : 1 < y) (hs : ↑y < B.radius)
    (a b : ℝ) (face : Prop) :
    IsCompact {z : ℝ × ℝ | z ∈ Icc 1 x ×ˢ Icc 1 y ∧
      H₁ A B a z.1 z.2 ≤ 1 ∧ (face → H₂ A B b z.1 z.2 ≤ 1)} := by
  let K := Icc 1 x ×ˢ Icc 1 y
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hf := ((A.mgf_cont hx.le hr).comp (f:=Prod.fst) continuousOn_fst
    (show Set.MapsTo Prod.fst K (Icc 1 x) from fun _ h => h.1)).mul
      ((B.mgf_cont hy.le hs).comp continuousOn_snd (fun _ h => h.2))
  have hu : ContinuousOn (fun z : ℝ × ℝ => H₁ A B a z.1 z.2) K :=
    hf.mul (continuousOn_const.add (continuousOn_const.mul (continuousOn_fst.inv₀
      (fun _ h => (zero_lt_one.trans_le h.1.1).ne'))))
  have hv : ContinuousOn (fun z : ℝ × ℝ => H₂ A B b z.1 z.2) K :=
    hf.mul (continuousOn_const.add (continuousOn_const.mul (continuousOn_snd.inv₀
      (fun _ h => (zero_lt_one.trans_le h.2.1).ne'))))
  have h₁ := hk.isClosed.isClosed_le hu continuousOn_const (g:=fun _ => (1:ℝ))
  have h₂ := hk.isClosed.isClosed_le hv continuousOn_const (g:=fun _ => (1:ℝ))
  by_cases h : face
  · simp only [h,true_implies]
    have he : {z : ℝ × ℝ | z ∈ K ∧ H₁ A B a z.1 z.2 ≤ 1 ∧ H₂ A B b z.1 z.2 ≤ 1} =
        {z ∈ K | H₁ A B a z.1 z.2 ≤ 1} ∩ {z ∈ K | H₂ A B b z.1 z.2 ≤ 1} := by
      ext; simp
    exact hk.of_isClosed_subset (he.symm ▸ h₁.inter h₂) (fun _ h => h.1)
  simp only [h,false_implies,and_true]
  exact hk.of_isClosed_subset h₁ (fun _ h => h.1)


lemma compact_opt {P : ℝ → ℝ → Prop} {r s : ℝ}
    (hc : IsCompact {z : ℝ × ℝ | z ∈ Icc 1 r ×ˢ Icc 1 s ∧ P z.1 z.2})
    (u v : ℝ) (hu : u ∈ Icc 1 r) (hv : v ∈ Icc 1 s) (hp : P u v) :
    ∃ x y, x ∈ Icc 1 r ∧ y ∈ Icc 1 s ∧ P x y ∧ v ≤ y ∧
      ∀ a b, a ∈ Icc 1 r → b ∈ Icc 1 s → P a b → b ≤ y := by
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn ⟨(u,v),⟨hu,hv⟩,hp⟩ continuous_snd.continuousOn
  exact ⟨z.1,z.2,hz.1.1,hz.1.2,hz.2,hm (a:=(u,v)) ⟨⟨hu,hv⟩,hp⟩,
    fun a b ha hb hp => hm (a:=(a,b)) ⟨⟨ha,hb⟩,hp⟩⟩

lemma Stable.attain (h : Stable A B μ ν) (face : Prop) :
    ∃ x y, 1 < y ∧ Point A B μ x y ∧ (face → H₂ A B ν x y ≤ 1) ∧
      ∀ u v, Point A B μ u v → (face → H₂ A B ν u v ≤ 1) → v ≤ y := by
  obtain ⟨r,s,hr,hr',hs,hs',hb⟩ := h.box
  obtain ⟨u,v,hu,hu',hv,hv',hi,hf⟩ := h.seed
  have hp : Point A B μ u v := ⟨zero_lt_one.trans hu,hu',zero_lt_one.trans hv,hv',hi.le⟩
  obtain ⟨x,y,hx,hy,⟨h₁,h₂⟩,hvy,hmax⟩ :=
    compact_opt (P:=fun x y => H₁ A B μ x y ≤ 1 ∧ (face → H₂ A B ν x y ≤ 1))
      (compact_box hr hr' hs hs' μ ν face) u v (hb u v hp hv).1 (hb u v hp hv).2
      ⟨hi.le,fun _ => hf.le⟩
  have hy' := hv.trans_le hvy
  refine ⟨x,y,hy',⟨zero_lt_one.trans_le hx.1,(WithTop.coe_le_coe.mpr hx.2).trans_lt hr',
    zero_lt_one.trans hy',(WithTop.coe_le_coe.mpr hy.2).trans_lt hs',h₁⟩,h₂,?_⟩
  intro a b ha hbf
  rcases le_or_gt b 1 with h₀|h₀
  · exact h₀.trans hy'.le
  exact hmax a b (hb a b ha h₀).1 (hb a b ha h₀).2 ⟨ha.2.2.2.2,hbf⟩

lemma Stable.top (h : Stable A B μ ν) :
    ∃ x y, 1 < y ∧ TopPoint A B μ x y := by
  obtain ⟨x,y,hy,hp,_,hm⟩ := h.attain False
  exact ⟨x,y,hy,hp,fun u v hu => hm u v hu (by simp)⟩

lemma Stable.maximum (h : Stable A B μ ν) :
    ∃ x y, 1 < y ∧ Max A B μ ν x y := by
  obtain ⟨x,y,hy,hp,hf,hm⟩ := h.attain True
  exact ⟨x,y,hy,hp,hf trivial,fun u v hu hv => hm u v hu (fun _ => hv)⟩

lemma Stable.greatest (h : Stable A B μ ν) (hy : 1 < y)
    (hm : Max A B μ ν x y) : IsGreatest (feasible A B μ ν) y := by
  obtain ⟨hp,hf,hmax⟩ := hm
  refine ⟨⟨hy,hp.2.2.2.1,x,(h.point_gt hp hy).le,hp.2.1,hp.2.2.2.2,hf⟩,?_⟩
  rintro z ⟨hz,hs,w,hw,hr,hi,hf'⟩
  exact hmax w z ⟨zero_lt_one.trans_le hw,hr,zero_lt_one.trans hz,hs,hi⟩ hf'


lemma Stable.zero_atom (h : Stable A B μ ν) : 0 < A.pmf 0 := by
  have hh := mgf_linear A (by norm_num : (0:ℝ) ≤ 0)
    ((WithTop.coe_lt_coe.mpr zero_lt_one).trans A.one_lt_radius)
  have he : A.mgf 0 = A.pmf 0 := by
    unfold ArrivalLaw.mgf
    rw [tsum_eq_single 0]
    · simp
    intro k hk
    simp [zero_pow hk]
  rw [he] at hh
  linarith [h.load,h.service.2]

lemma inverse_mix (hx : 0 < x) (hz : 0 < z) (hn : x ≠ z)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    (a*x+b*z)⁻¹ < a*x⁻¹+b*z⁻¹ := by
  have h₀ := add_pos (mul_pos ha hx) (mul_pos hb hz)
  have he : (a*x⁻¹+b*z⁻¹-(a*x+b*z)⁻¹)*(x*z*(a*x+b*z)) =
      a*b*(x-z)^2 := by
    field_simp
    linear_combination x*z*(a+b+1)*hab
  have hh := (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))).trans_eq he.symm
  exact sub_pos.mp (pos_of_mul_pos_left hh (by positivity))

lemma Stable.strict_mix (h : Stable A B μ ν) (hx : 0 < x) (hr : ↑x < A.radius)
    (hz : 0 < z) (hs : ↑z < A.radius) (hn : x ≠ z)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    J A μ (a*x+b*z) < a*J A μ x+b*J A μ z := by
  let w := a*x+b*z
  have hw : 0 < w := add_pos (mul_pos ha hx) (mul_pos hb hz)
  have hwr : ↑w < A.radius := by
    have hh : w ≤ max x z := calc
      _ ≤ a*max x z+b*max x z := add_le_add (mul_le_mul_of_nonneg_left
        (le_max_left _ _) ha.le) (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)
      _ = _ := by rw [← add_mul,hab,one_mul]
    exact (WithTop.coe_le_coe.mpr hh).trans_lt (by rcases max_choice x z with h'|h' <;> simp [h',hr,hs])
  let f := fun (x : ℝ) (k : ℕ) => A.pmf k*x^k * success μ x
  have hf (r : ℝ) (hp : 0 < r) (hu : ↑r < A.radius) : HasSum (f r) (J A μ r) :=
    (A.summable_mgf r hp.le hu).hasSum.mul_right _
  have h₀ : f w 0 < f x 0*a+f z 0*b := by
    have hh := mul_lt_mul_of_pos_left (inverse_mix hx hz hn ha hb hab)
      (mul_pos h.zero_atom h.service.1)
    unfold f success w
    simp only [pow_zero,mul_one]
    linear_combination hh + (A.pmf 0*(μ-1))*hab
  have hpow (n : ℕ) : w^n ≤ a*x^n+b*z^n := by
    simpa [smul_eq_mul,w] using (convexOn_pow (𝕜:=ℝ) n).2
      (show x ∈ Ici (0:ℝ) from hx.le) (show z ∈ Ici (0:ℝ) from hz.le) ha.le hb.le hab
  have hle (n : ℕ) : f w n ≤ f x n*a+f z n*b := by
    cases n with
    | zero => exact h₀.le
    | succ n =>
      have e (r : ℝ) (hp : 0 < r) :
          f r (n+1) = A.pmf (n+1)*((1-μ)*r^(n+1)+μ*r^n) := by
        unfold f success
        rw [pow_succ];field_simp
      rw [e w hw,e x hx,e z hz]
      linarith only [mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (hpow (n+1)) (sub_nonneg.mpr h.service.2))
          (mul_le_mul_of_nonneg_left (hpow n) h.service.1.le)) (A.pmf_nonneg (n+1))]
  have ht := ((hf x hx hr).mul_right a).add ((hf z hz hs).mul_right b)
  have hl := Summable.tsum_lt_tsum hle (i:=0) h₀ (hf w hw hwr).summable ht.summable
  rw [(hf w hw hwr).tsum_eq,ht.tsum_eq] at hl
  simpa only [mul_comm _ a,mul_comm _ b] using hl

lemma mgf_at (hx : 1 < x) (hr : ↑x < A.radius) :
    ContinuousAt A.mgf x ∧ ∀ᶠ z : ℝ in 𝓝 x, 1 < z ∧ ↑z < A.radius := by
  obtain ⟨r,⟨hr₁,_⟩,hr'⟩ := A.room hr (lt_add_of_pos_right _ one_pos)
  have hh : ∀ᶠ z : ℝ in 𝓝 x, 1 < z ∧ z < r := (lt_mem_nhds hx).and (gt_mem_nhds hr₁)
  exact ⟨(A.mgf_cont (hx.trans hr₁).le hr').continuousAt
    (Icc_mem_nhds hx hr₁),hh.mono fun _ h => ⟨h.1,(WithTop.coe_lt_coe.mpr h.2).trans hr'⟩⟩

lemma success_at (a : ℝ) (hx : 1 < x) : ContinuousAt (success a) x :=
  continuousAt_const.add (continuousAt_const.mul (continuousAt_id.inv₀ (zero_lt_one.trans hx).ne'))

lemma raise (hx : 1 < x) (hr : ↑x < A.radius) (hy : 1 < y) (hs : ↑y < B.radius)
    (hi : H₁ A B μ x y < 1) (hf : H₂ A B ν x y < 1) :
    ∃ z, y < z ∧ Point A B μ x z ∧ H₂ A B ν x z ≤ 1 := by
  obtain ⟨hc,ht⟩ := mgf_at hy hs
  have hg : ContinuousAt (H₁ A B μ x) y :=
    (continuousAt_const.mul hc).mul continuousAt_const
  have hh : ContinuousAt (H₂ A B ν x) y :=
    (continuousAt_const.mul hc).mul (success_at _ hy)
  have hall := ht.and ((hg.eventually (gt_mem_nhds hi)).and (hh.eventually (gt_mem_nhds hf)))
  obtain ⟨z,⟨⟨hz,hzr⟩,hz₁,hz₂⟩,hyz⟩ :=
    ((hall.filter_mono (show 𝓝[>] y ≤ 𝓝 y from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  exact ⟨z,hyz,⟨zero_lt_one.trans hx,hr,zero_lt_one.trans hz,hzr,hz₁.le⟩,hz₂.le⟩

lemma Stable.active (h : Stable A B μ ν) (hy : 1 < y) (hm : Max A B μ ν x y) :
    H₁ A B μ x y = 1 := by
  have hx := h.point_gt hm.1 hy
  obtain ⟨⟨_,hr,_,hs,hi⟩,hf,hmax⟩ := hm
  refine hi.eq_of_not_lt ?_
  intro hlt
  obtain ⟨hc,ht⟩ := mgf_at hx hr
  have hg : ContinuousAt (fun z => H₁ A B μ z y) x :=
    (hc.mul continuousAt_const).mul (success_at _ hx)
  have hall := ht.and (hg.eventually (gt_mem_nhds hlt))
  obtain ⟨z,⟨⟨hz,hzr⟩,hz₁⟩,hzx⟩ :=
    ((hall.filter_mono (show 𝓝[<] x ≤ 𝓝 x from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  have hz₂ : H₂ A B ν z y < 1 := by
    refine lt_of_lt_of_le ?_ hf
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (A.mgf_strictMono (zero_lt_one.trans hz) hzx hr) (B.mgf_pos (zero_lt_one.trans hy) hs))
      (success_pos ⟨h.solo.1.le,h.solo.2⟩ (zero_lt_one.trans hy))
  obtain ⟨w,hw,hp,hq⟩ := raise hz hzr hy hs hz₁ hz₂
  exact hw.not_ge (hmax z w hp hq)

lemma Stable.perturb (h : Stable A B μ ν) (hy : 1 < y)
    (hp : Point A B μ x y) (hz : Point A B μ z y) (hn : x ≠ z)
    (face : Prop) (hf : face → H₂ A B ν x y < 1) :
    ∃ u v, y < v ∧ Point A B μ u v ∧ (face → H₂ A B ν u v ≤ 1) := by
  have hx := h.point_gt hp hy
  have hz' := h.point_gt hz hy
  obtain ⟨hc,ht⟩ := mgf_at hx hp.2.1
  let W := fun t : ℝ => (1-t)*x+t*z
  have hw : Tendsto W (𝓝 0) (𝓝 x) := by
    have hc' : ContinuousAt W 0 := by unfold W; fun_prop
    simpa [show W 0 = x by simp [W]] using hc'.tendsto
  have hf' : ∀ᶠ t in 𝓝 0, face → H₂ A B ν (W t) y < 1 := by
    by_cases h' : face
    · have hc' : ContinuousAt (fun r => H₂ A B ν r y) x :=
        (hc.mul continuousAt_const).mul continuousAt_const
      exact ((hc'.tendsto.comp hw).eventually (gt_mem_nhds (hf h'))).mono
        fun _ h'' _ => h''
    exact Eventually.of_forall fun _ h'' => False.elim (h' h'')
  have hall := (hw.eventually ht).and (hf'.and (gt_mem_nhds zero_lt_one))
  obtain ⟨t,⟨⟨hu,hur⟩,hf'',ht₁⟩,ht₀⟩ :=
    ((hall.filter_mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  change 0 < t at ht₀
  have hi : H₁ A B μ (W t) y < 1 := by
    have hMix := h.strict_mix hp.1 hp.2.1 hz.1 hz.2.1 hn (sub_pos.mpr ht₁) ht₀ (by ring)
    have ht' := mul_lt_mul_of_pos_right hMix (B.mgf_pos hp.2.2.1 hp.2.2.2.1)
    have hl := mul_le_mul_of_nonneg_left hp.2.2.2.2 (sub_pos.mpr ht₁).le
    have hr := mul_le_mul_of_nonneg_left hz.2.2.2.2 ht₀.le
    unfold H₁ at hl hr ⊢
    unfold W
    unfold J at ht'
    linarith only [hl,hr,ht']
  by_cases h' : face
  · obtain ⟨v,hv,hp',hg⟩ := raise hu hur hy hp.2.2.2.1 hi (hf'' h')
    exact ⟨_,v,hv,hp',fun _ => hg⟩
  obtain ⟨hc',ht'⟩ := mgf_at hy hp.2.2.2.1
  have hg : ContinuousAt (H₁ A B μ (W t)) y :=
    (continuousAt_const.mul hc').mul continuousAt_const
  obtain ⟨v,⟨⟨hv,hvr⟩,hvi⟩,hyv⟩ := (((ht'.and (hg.eventually (gt_mem_nhds hi))).filter_mono
    (show 𝓝[>] y ≤ 𝓝 y from nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  exact ⟨_,v,hyv,⟨zero_lt_one.trans hu,hur,zero_lt_one.trans hv,hvr,hvi.le⟩,fun he => False.elim (h' he)⟩

lemma Stable.unique_top (h : Stable A B μ ν) (hy : 1 < y)
    (ht : TopPoint A B μ x y) (hp : Point A B μ z y) : x = z := by
  by_contra hn
  obtain ⟨u,v,hv,hu,_⟩ := h.perturb hy ht.1 hp hn False (by simp)
  exact hv.not_ge (ht.2 u v hu)

lemma Stable.split (h : Stable A B μ ν) (hy : 1 < y)
    (ht : TopPoint A B μ z w) (hm : Max A B μ ν x y) :
    (H₂ A B ν z w ≤ 1 → x = z ∧ y = w) ∧
    (1 < H₂ A B ν z w → y < w ∧ Cross A B μ ν x y) := by
  have hyw := ht.2 x y hm.1
  constructor
  · intro hf
    have he := hyw.antisymm (hm.2.2 z w ht.1 hf)
    subst w
    exact ⟨(h.unique_top hy ht hm.1).symm,rfl⟩
  intro hf
  have hlt := hyw.lt_of_ne (by
    intro he
    subst w
    have he := h.unique_top hy ht hm.1
    exact hf.not_ge (he.symm ▸ hm.2.1))
  refine ⟨hlt,h.point_gt hm.1 hy,hm.1.2.1,hy,hm.1.2.2.2.1,h.active hy hm,hm.2.1.eq_of_not_lt ?_⟩
  intro h'
  have hi : H₁ A B μ z y < 1 := by
    have hq := B.mgf_strictMono (zero_lt_one.trans hy) hlt ht.1.2.2.2.1
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hq
      (A.mgf_pos ht.1.1 ht.1.2.1)) (success_pos ⟨h.service.1.le,h.service.2⟩ ht.1.1)).trans_le
      ht.1.2.2.2.2
  have hn : x ≠ z := by
    intro he
    rw [← he,h.active hy hm] at hi
    exact lt_irrefl _ hi
  have hp : Point A B μ z y := ⟨ht.1.1,ht.1.2.1,hm.1.2.2.1,hm.1.2.2.2.1,hi.le⟩
  obtain ⟨u,v,hv,hu,hf'⟩ := h.perturb hy hm.1 hp hn True (fun _ => h')
  exact hv.not_ge (hm.2.2 u v hu (hf' trivial))


lemma Stable.cross_eq (h : Stable A B μ ν) (hc : Cross A B μ ν x y) :
    D μ x = D ν y ∧ R A B μ ν x y = 1 := by
  obtain ⟨hx,hr,hy,hs,h₁,h₂⟩ := hc
  have h₀ := mul_pos (A.mgf_pos (zero_lt_one.trans hx) hr) (B.mgf_pos (zero_lt_one.trans hy) hs)
  have hh := mul_left_cancel₀ h₀.ne' (show A.mgf x * B.mgf y * success μ x =
    A.mgf x * B.mgf y * success ν y from h₁.trans h₂.symm)
  rw [success_eq,success_eq] at hh
  have he : D μ x = D ν y := by linarith only [hh]
  have hr' := residual h.service.1 h.solo.1 hx hr hy hs he
  rw [h₁,sub_self] at hr'
  exact ⟨he,sub_eq_zero.mp ((mul_eq_zero.mp hr'.symm).resolve_left (D_range h.service.1 hx).1.ne')⟩

lemma Stable.cross_order (h : Stable A B μ ν) (hc : Cross A B μ ν x y) (hd : Cross A B μ ν z w) :
    x ≤ z := by
  obtain ⟨he,hr⟩ := h.cross_eq hc
  obtain ⟨hf,hs⟩ := h.cross_eq hd
  by_contra! hlt
  have ht : D μ z < D μ x := mul_lt_mul_of_pos_left (sub_lt_sub_left
    (inv_strictAnti₀ (zero_lt_one.trans hd.1) hlt) _) h.service.1
  rw [hf,he] at ht
  have hw := (X_mono h.solo.1 ht (D_range h.solo.1 hc.2.2.1).2)
  rw [X_D h.solo.1,X_D h.solo.1] at hw
  have hh := radial_strict h.service h.solo hd.1.le hlt hc.2.1 hd.2.2.1.le hw.le hc.2.2.2.1
  exact hh.ne (hs.trans hr.symm)

lemma Stable.cross_unique (h : Stable A B μ ν) (hc : Cross A B μ ν x y) (hd : Cross A B μ ν z w) :
    x = z ∧ y = w := by
  have he := (h.cross_order hc hd).antisymm (h.cross_order hd hc)
  subst z
  have hh := congrArg (X ν) ((h.cross_eq hc).1.symm.trans (h.cross_eq hd).1)
  rw [X_D h.solo.1,X_D h.solo.1] at hh
  exact ⟨rfl,hh⟩
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Taper
