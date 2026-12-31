module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section

/-! ## Trajectory -/

/-! ## Schedule -/

open Filter Topology Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Control

/-- The trace-normalized eigenvalue data. Repeated and zero eigenvalues are allowed. -/
structure Spectrum (n : ℕ) where
  pos : 0 < n
  eig : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ eig i
  trace : ∑ i, eig i = n

variable {n : ℕ} (a : Spectrum n)

def p (i : Fin n) (s : ℝ) := a.eig i / (1+s*a.eig i)
def mean (s : ℝ) := (∑ i, p a i s) / n
def spent (s : ℝ) := (∑ i, Real.log (1+s*a.eig i)) / n

include a in
theorem dim : 0 < (n : ℝ) := by exact_mod_cast a.pos
theorem exists_pos : ∃ i, 0 < a.eig i := by
  by_contra! h
  have ht := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
  rw [a.trace] at ht
  exact (dim a).not_ge ht

theorem den {s : ℝ} (hs : 0 ≤ s) (i : Fin n) : 0 < 1+s*a.eig i := by
  have h := a.nonneg i
  positivity

theorem p_nonneg {s : ℝ} (hs : 0 ≤ s) (i : Fin n) : 0 ≤ p a i s :=
  div_nonneg (a.nonneg i) (den a hs i).le

theorem mean_pos {s : ℝ} (hs : 0 ≤ s) : 0 < mean a s := by
  obtain ⟨i,hi⟩ := exists_pos a
  exact div_pos (Finset.sum_pos' (fun j _ => p_nonneg a hs j)
    ⟨i,Finset.mem_univ _,div_pos hi (den a hs i)⟩) (dim a)

theorem p_prime {s : ℝ} (hs : 0 ≤ s) (i : Fin n) :
    HasDerivAt (p a i) (-(p a i s)^2) s := by
  convert (hasDerivAt_const s (a.eig i)).div
    (((hasDerivAt_id' s).mul_const (a.eig i)).const_add 1) (den a hs i).ne' using 1
  · rfl
  unfold p
  field_simp [den a hs i]
  ring

theorem spent_prime {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (spent a) (mean a s) s := by
  have hd (i : Fin n) : HasDerivAt (fun u => Real.log (1+u*a.eig i)) (p a i s) s := by
    simpa [p] using ((((hasDerivAt_id' s).mul_const (a.eig i)).const_add 1).log (den a hs i).ne')
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)).div_const n

theorem spent_mono : StrictMonoOn (spent a) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ h => (spent_prime a h).continuousAt.continuousWithinAt
  · intro s hs
    have h : 0 ≤ s := interior_subset hs
    rw [(spent_prime a h).deriv]
    exact mean_pos a h

theorem spent_zero : spent a 0 = 0 := by simp [spent]

theorem exists_start {L : ℝ} (hL : 0 < L) :
    ∃! s, 0 < s ∧ spent a s = L := by
  obtain ⟨i,hi⟩ := exists_pos a
  let u := Real.exp (n*L)/a.eig i
  have hu : 0 < u := by unfold u; positivity
  have h1 : L ≤ spent a u := by
    unfold spent
    rw [le_div_iff₀ (dim a)]
    apply le_trans _ (Finset.single_le_sum (f := fun j => Real.log (1+u*a.eig j))
      (fun j _ => Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hu.le (a.nonneg j))))
      (Finset.mem_univ i))
    rw [show u*a.eig i = Real.exp (n*L) from div_mul_cancel₀ _ hi.ne',mul_comm L]
    exact ((Real.log_exp _).symm.le.trans (Real.log_le_log (by positivity) (by linarith)))
  have hc : ContinuousOn (spent a) (Icc 0 u) :=
    fun _ h => (spent_prime a h.1).continuousAt.continuousWithinAt
  obtain ⟨s,hs,h⟩ := intermediate_value_Icc hu.le hc
    (show L ∈ Icc _ _ from ⟨by rw [spent_zero];exact hL.le,h1⟩)
  have hp : 0 < s := hs.1.lt_of_ne (by rintro rfl;rw [spent_zero] at h;linarith)
  exact ⟨s,⟨hp,h⟩,fun t ht => (spent_mono a).injOn ht.1.le hp.le (ht.2.trans h.symm)⟩

/-- Classical trajectories are continuous up to both endpoints and satisfy the
differential equations on the open interval. -/
structure Schedule (L s₀ : ℝ) (s : ℝ → ℝ) : Prop where
  start : s 0 = s₀
  cont : ContinuousOn s (Icc 0 L)
  nonneg : ∀ t ∈ Icc 0 L, 0 ≤ s t
  ode : ∀ t ∈ Ioo 0 L, HasDerivAt s (-1/mean a (s t)) t

theorem schedule_exists {L s₀ : ℝ} (hL : 0 < L) (hs : 0 < s₀) (hstart : spent a s₀ = L) :
    ∃ s, Schedule a L s₀ s := by
  have he (t : ℝ) (ht : t ∈ Icc 0 L) : ∃ x ∈ Icc 0 s₀, spent a x = L-t := by
    apply intermediate_value_Icc hs.le
    · exact fun _ h => (spent_prime a h.1).continuousAt.continuousWithinAt
    · rw [spent_zero,hstart]
      exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  let s (t : ℝ) := if h : t ∈ Icc 0 L then (he t h).choose else 0
  have h (t : ℝ) (ht : t ∈ Icc 0 L) : s t ∈ Icc 0 s₀ ∧ spent a (s t) = L-t := by
    simpa only [s,dite_eq_left ht] using (he t ht).choose_spec
  have hc : ContinuousOn s (Icc 0 L) := by
    intro t ht
    obtain ⟨hp,hq⟩ := h t ht
    apply tendsto_order.2
    constructor
    · intro b hb
      by_cases h0 : 0 ≤ b
      · have hh := spent_mono a h0 hp.1 hb
        rw [hq] at hh
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
          (gt_mem_nhds (show t < L-spent a b by linarith))] with u hu h'
        exact (spent_mono a).lt_iff_lt h0 (h u hu).1.1 |>.mp (by rw [(h u hu).2]; linarith)
      · filter_upwards [self_mem_nhdsWithin] with u hu using (lt_of_not_ge h0).trans_le (h u hu).1.1
    · intro b hb
      have h0 := hp.1.trans hb.le
      have hh := spent_mono a hp.1 h0 hb
      rw [hq] at hh
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds (show L-spent a b < t by linarith))] with u hu h'
      exact (spent_mono a).lt_iff_lt (h u hu).1.1 h0 |>.mp (by rw [(h u hu).2]; linarith)
  have h0 := h 0 (left_mem_Icc.mpr hL.le)
  refine ⟨s,(spent_mono a).injOn h0.1.1 hs.le (by rw [h0.2,hstart,sub_zero]),
    hc, fun t ht => (h t ht).1.1,?_⟩
  intro t ht
  have hmem := Ioo_subset_Icc_self ht
  have hpos := (h t hmem).1.1
  have hu : ∀ᶠ u in 𝓝 t, L-spent a (s u) = u := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u h' using by rw [(h u h').2];ring
  have hd := HasDerivAt.of_local_left_inverse
    (hc.continuousAt (Icc_mem_nhds ht.1 ht.2)) ((spent_prime a hpos).const_sub L)
    (neg_ne_zero.mpr (mean_pos a hpos).ne') hu
  simpa [neg_div,one_div] using hd

variable {a : Spectrum n} {L s₀ : ℝ} {s : ℝ → ℝ}

theorem constant_path {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 L))
    (hd : ∀ u ∈ Ioo 0 L, HasDerivAt f 0 u) {t : ℝ} (ht : t ∈ Icc 0 L) : f t = f 0 := by
  rcases ht.1.eq_or_lt with h|h
  · exact congrArg f h.symm
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h
    (hc.mono (Icc_subset_Icc le_rfl ht.2)) (fun u hu => hd u ⟨hu.1,hu.2.trans_le ht.2⟩)
  exact sub_eq_zero.mp (by simpa using ((eq_div_iff (sub_pos.mpr h).ne').mp he).symm)

theorem Schedule.identity (h : Schedule a L s₀ s) (hstart : spent a s₀ = L)
    {t : ℝ} (ht : t ∈ Icc 0 L) : spent a (s t) + t = L := by
  let f (u : ℝ) := spent a (s u) + u
  have hc : ContinuousOn f (Icc 0 L) := by
    intro u hu
    exact (((spent_prime a (h.nonneg _ hu)).continuousAt.comp_continuousWithinAt
      (h.cont _ hu)).add continuousWithinAt_id)
  have hd (u : ℝ) (hu : u ∈ Ioo 0 L) : HasDerivAt f 0 u := by
    have hp := h.nonneg _ (Ioo_subset_Icc_self hu)
    convert ((spent_prime a hp).comp u (h.ode _ hu)).add (hasDerivAt_id' u) using 1
    · rfl
    field_simp [(mean_pos a hp).ne']
    ring
  have hh := constant_path hc hd ht
  simpa [f,h.start,hstart] using hh

theorem Schedule.bounds (h : Schedule a L s₀ s) (hs : 0 < s₀) (hstart : spent a s₀ = L)
    {t : ℝ} (ht : t ∈ Icc 0 L) : s t ∈ Icc 0 s₀ := by
  refine ⟨h.nonneg _ ht,((spent_mono a).le_iff_le (h.nonneg _ ht) hs.le).mp ?_⟩
  linarith [h.identity hstart ht,ht.1]

theorem Schedule.finish (h : Schedule a L s₀ s) (hL : 0 < L) (hstart : spent a s₀ = L) :
    s L = 0 := by
  have ht := right_mem_Icc.mpr hL.le
  exact (spent_mono a).injOn (h.nonneg _ ht) (le_refl (0:ℝ))
    (by rw [spent_zero];linarith [h.identity hstart ht])

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Control

/-! ## Comparison -/

open Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Control
variable {n : ℕ} {L : ℝ} {g v w : Fin n → ℝ → ℝ}

def noise (g v : Fin n → ℝ → ℝ) (t : ℝ) := (∑ i, (g i t)^2 * v i t) / n

structure Solution (L : ℝ) (g v : Fin n → ℝ → ℝ) : Prop where
  init : ∀ i, v i 0 = 1
  cont : ∀ i, ContinuousOn (v i) (Icc 0 L)
  ode : ∀ i, ∀ t ∈ Ioo 0 L, HasDerivAt (v i) (-2*g i t*v i t + noise g v t) t

theorem path_mono {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 L))
    (hd : ∀ u ∈ Ioo 0 L, ∃ d : ℝ, HasDerivAt f d u ∧ 0 ≤ d) : MonotoneOn f (Icc 0 L) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
  · intro u hu
    exact (hd u (by rwa [interior_Icc] at hu)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro u hu
    obtain ⟨d,he,h⟩ := hd u (by rwa [interior_Icc] at hu)
    rwa [he.deriv]

theorem Solution.positive (h : Solution L g v) (hn : 0 < (n:ℝ)) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc 0 L) : 0 < v i t := by
  let bad (j : Fin n) := Icc (0:ℝ) L ∩ v j ⁻¹' Iic 0
  have hc (j : Fin n) : IsCompact (bad j) :=
    isCompact_Icc.of_isClosed_subset ((h.cont j).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic) inter_subset_left
  by_contra! hh
  obtain ⟨b,hb,hle⟩ := (isCompact_iUnion hc).exists_isLeast
    ⟨t,mem_iUnion.mpr ⟨i,ht,hh⟩⟩
  obtain ⟨j,hb,hj⟩ := mem_iUnion.mp hb
  change b ∈ Icc 0 L at hb
  change v j b ≤ 0 at hj
  have hpos (u : ℝ) (hu : u ∈ Ioo 0 b) (k : Fin n) : 0 < v k u := by
    by_contra! hy
    exact hu.2.not_ge (hle (mem_iUnion.mpr ⟨k,⟨hu.1.le,hu.2.le.trans hb.2⟩,hy⟩))
  let f (u : ℝ) := Real.exp (n*u)*v j u
  have hcf : ContinuousOn f (Icc 0 b) :=
    (show ContinuousOn (fun u => Real.exp (n*u)) (Icc 0 b) by fun_prop).mul
      ((h.cont j).mono (Icc_subset_Icc le_rfl hb.2))
  have hf (u : ℝ) (hu : u ∈ Ioo 0 b) : ∃ d : ℝ, HasDerivAt f d u ∧ 0 ≤ d := by
    have he := (((hasDerivAt_id' u).const_mul (n:ℝ)).exp).mul
      (h.ode j u ⟨hu.1,hu.2.trans_le hb.2⟩)
    refine ⟨_,he,?_⟩
    have hi := Finset.single_le_sum (f := fun k => (g k u)^2*v k u)
      (fun k _ => mul_nonneg (sq_nonneg _) (hpos u hu k).le) (Finset.mem_univ j)
    have hs : 0 ≤ n*v j u + (-2*g j u*v j u + noise g v u) := by
      unfold noise
      rw [← add_assoc,add_comm,← neg_le_iff_add_nonneg, le_div_iff₀ hn]
      nlinarith [mul_nonneg (sq_nonneg ((n:ℝ)-g j u)) (hpos u hu j).le]
    linarith [mul_nonneg (Real.exp_pos ((n:ℝ)*u)).le hs]
  have hm := path_mono hcf hf
  have hb' := hm (left_mem_Icc.mpr hb.1) (right_mem_Icc.mpr hb.1) hb.1
  simp [f,h.init] at hb'
  linarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos ((n:ℝ)*b)).le hj]

def energy (v w : Fin n → ℝ → ℝ) (u : ℝ) := ∑ i, (v i u-w i u)^2

theorem energy_bound (hn : 0 < (n:ℝ)) (u : ℝ)
    (hg : ∀ i, 0 ≤ g i u ∧ g i u ≤ n) :
    (∑ i, 2*(v i u-w i u)*((-2*g i u*v i u + noise g v u)-
      (-2*g i u*w i u + noise g w u))) ≤ (1+(n:ℝ)^4)*energy v w u := by
  let z := noise g v u - noise g w u
  let d (i : Fin n) := v i u - w i u
  have h1 : ∑ i, (g i u)^2*d i = z*n := by
    unfold z noise d
    simp only [mul_sub,Finset.sum_sub_distrib,sub_mul,div_mul_cancel₀ _ hn.ne']
  have h2 (i : Fin n) : 2*z*((g i u)^2*d i) ≤ z^2 + (n:ℝ)^4*(d i)^2 := by
    have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hg i).1 (hg i).2 4) (sq_nonneg (d i))
    nlinarith [sq_nonneg (z-(g i u)^2*d i)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h2 i)
  rw [← Finset.mul_sum,h1,Finset.sum_add_distrib,Finset.sum_const, ← Finset.mul_sum] at hs
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have h3 (i : Fin n) :
      2*(v i u-w i u)*((-2*g i u*v i u + noise g v u)-
        (-2*g i u*w i u + noise g w u)) ≤ (d i)^2 + z^2 := by
    unfold d z
    nlinarith [sq_nonneg ((v i u-w i u)-(noise g v u-noise g w u)),
      mul_nonneg (hg i).1 (sq_nonneg (v i u-w i u))]
  refine (Finset.sum_le_sum (fun i _ => h3 i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const]
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (∑ i, d i ^2) + (n:ℝ)*z^2 ≤ (1+(n:ℝ)^4)*(∑ i, d i ^2)
  linarith

theorem Solution.unique (h : Solution L g v) (k : Solution L g w) (hn : 0 < (n:ℝ))
    (hg : ∀ u ∈ Ioo 0 L, ∀ i, 0 ≤ g i u ∧ g i u ≤ n)
    (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 L) : v i t = w i t := by
  let C := 1+(n:ℝ)^4
  let f (u : ℝ) := -(Real.exp (-C*u)*energy v w u)
  have hc : ContinuousOn f (Icc 0 L) := by
    apply ContinuousOn.neg
    apply ContinuousOn.mul
    · fun_prop
    exact continuousOn_finsetSum _ (fun j _ => ((h.cont j).sub (k.cont j)).pow 2)
  have hd (u : ℝ) (hu : u ∈ Ioo 0 L) : ∃ d : ℝ, HasDerivAt f d u ∧ 0 ≤ d := by
    have he := HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => ((h.ode i u hu).sub (k.ode i u hu)).pow 2)
    have hf := ((((hasDerivAt_id' u).const_mul (-C)).exp).mul he).neg
    refine ⟨_,hf,?_⟩
    have hb := energy_bound (v := v) (w := w) hn u (hg u hu)
    norm_num [Pi.sub_apply] at hb ⊢
    unfold C
    unfold energy at hb
    linarith [mul_le_mul_of_nonneg_left hb (Real.exp_pos (-((1+(n:ℝ)^4)*u))).le]
  have hm := path_mono hc hd (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have h0 : f 0 = 0 := by simp [f,energy,h.init,k.init]
  rw [h0] at hm
  have hh : energy v w t ≤ 0 := nonpos_of_mul_nonpos_right
    (neg_nonneg.mp hm) (Real.exp_pos _)
  have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => (v j t-w j t)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hi.trans hh) (sq_nonneg _)))

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Control

/-! ## Conservation -/

open Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Control
variable {n : ℕ} {L s₀ : ℝ} {a : Spectrum n} {s : ℝ → ℝ} {g v : Fin n → ℝ → ℝ}

def star (a : Spectrum n) (s : ℝ → ℝ) (i : Fin n) (t : ℝ) :=
  p a i (s t) / mean a (s t)

def potential (a : Spectrum n) (s : ℝ → ℝ) (v : Fin n → ℝ → ℝ) (t : ℝ) :=
  (∑ i, p a i (s t) * v i t) / n

def terminal (a : Spectrum n) (v : Fin n → ℝ → ℝ) (L : ℝ) :=
  (∑ i, a.eig i * v i L) / n

theorem star_bounds (h : Schedule a L s₀ s) (t : ℝ) (ht : t ∈ Icc 0 L) :
    (∀ i, 0 ≤ star a s i t ∧ star a s i t ≤ n) ∧
    (∑ i, star a s i t) / n = 1 := by
  have hs := h.nonneg _ ht
  have hm := mean_pos a hs
  have hn := dim a
  unfold star
  have hh : n * mean a (s t) = ∑ i, p a i (s t) := mul_div_cancel₀ _ hn.ne'
  constructor
  · intro i
    refine ⟨div_nonneg (p_nonneg a hs i) hm.le,?_⟩
    rw [div_le_iff₀ hm,hh]
    exact Finset.single_le_sum (fun j _ => p_nonneg a hs j) (Finset.mem_univ i)
  · simp only [div_eq_mul_inv,← Finset.sum_mul,← hh]
    field_simp

theorem potential_cont (h : Schedule a L s₀ s) (k : Solution L g v) :
    ContinuousOn (potential a s v) (Icc 0 L) := by
  unfold potential
  apply ContinuousOn.div_const
  apply continuousOn_finsetSum
  intro i _
  refine ContinuousOn.mul ?_ (k.cont i)
  intro u hu
  exact (p_prime a (h.nonneg _ hu) i).continuousAt.comp_continuousWithinAt (h.cont _ hu)

theorem potential_deriv (h : Schedule a L s₀ s) (k : Solution L g v)
    {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt (potential a s v)
      ((∑ i, mean a (s t)*v i t*(g i t-star a s i t)^2) / n) t := by
  have hs := h.nonneg _ (Ioo_subset_Icc_self ht)
  have hm := mean_pos a hs
  have hn := dim a
  have hd (i : Fin n) :=
    (((p_prime a hs i).comp t (h.ode t ht)).mul (k.ode i t ht))
  convert (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)).div_const n using 1
  · rfl
  congr 1
  have he (i : Fin n) : mean a (s t)*v i t*(g i t-star a s i t)^2 =
      (-(p a i (s t))^2*(-1/mean a (s t))*v i t + p a i (s t)*(-2*g i t*v i t)) +
      mean a (s t)*((g i t)^2*v i t) := by
    unfold star
    field_simp
    ring
  simp only [Function.comp_apply,he,mul_add,←add_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum,← Finset.sum_mul]
  unfold noise
  rw [← show n * mean a (s t) = ∑ i, p a i (s t) from mul_div_cancel₀ _ hn.ne']
  rw [show (n : ℝ)*mean a (s t)*((∑ i, g i t ^2*v i t)/n) =
    mean a (s t)*(∑ i, g i t ^2*v i t) by field_simp]

theorem potential_start (h : Schedule a L s₀ s) (k : Solution L g v) :
    potential a s v 0 = mean a s₀ := by simp [potential,h.start,k.init,mean]

theorem potential_end (h : Schedule a L s₀ s) (hL : 0 < L) (hstart : spent a s₀ = L)
    (v : Fin n → ℝ → ℝ) : potential a s v L = terminal a v L := by
  simp [potential,terminal,h.finish hL hstart,p]

theorem conservation (h : Schedule a L s₀ s) (k : Solution L (star a s) v)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    potential a s v t = mean a s₀ := by
  rw [← potential_start h k]
  apply constant_path (potential_cont h k) _ ht
  intro u hu
  simpa using potential_deriv h k hu

theorem optimality (h : Schedule a L s₀ s) (k : Solution L g v)
    (hL : 0 < L) (hstart : spent a s₀ = L) :
    mean a s₀ ≤ terminal a v L := by
  rw [← potential_start h k,← potential_end h hL hstart]
  refine path_mono (potential_cont h k) ?_ (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le) hL.le
  intro t ht
  refine ⟨_,potential_deriv h k ht,div_nonneg (Finset.sum_nonneg ?_) (dim a).le⟩
  intro i _
  have hi := Ioo_subset_Icc_self ht
  exact mul_nonneg (mul_nonneg (mean_pos a (h.nonneg t hi)).le
    (k.positive (dim a) i hi).le) (sq_nonneg _)

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Control

/-! ## Trajectory -/

open Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Control
variable {n : ℕ} {L s₀ : ℝ} {a : Spectrum n} {s : ℝ → ℝ} {g v : Fin n → ℝ → ℝ}

def q (a : Spectrum n) (s₀ : ℝ) :=
  (∑ i, (s₀*a.eig i/(1+s₀*a.eig i))^2)/(∑ i, s₀*a.eig i/(1+s₀*a.eig i))

def profile (a : Spectrum n) (s₀ : ℝ) (i : Fin n) (u : ℝ) :=
  let r := (1+u*a.eig i)/(1+s₀*a.eig i)
  r*(r + q a s₀/s₀ * (s₀-u))

def trajectory (a : Spectrum n) (s₀ : ℝ) (s : ℝ → ℝ) (i : Fin n) (t : ℝ) :=
  profile a s₀ i (s t)

theorem q_bounds (a : Spectrum n) (h : 0 < s₀) : 0 < q a s₀ ∧ q a s₀ < 1 := by
  let b (i : Fin n) := s₀*a.eig i/(1+s₀*a.eig i)
  have hl (i : Fin n) : 0 ≤ b i := div_nonneg (mul_nonneg h.le (a.nonneg i)) (den a h.le i).le
  have hu (i : Fin n) : b i < 1 := (div_lt_one (den a h.le i)).2 (by linarith)
  obtain ⟨i,hi⟩ := exists_pos a
  have hp : 0 < b i := div_pos (mul_pos h hi) (den a h.le i)
  have hs : 0 < ∑ j, b j := Finset.sum_pos' (fun j _ => hl j) ⟨i,Finset.mem_univ _,hp⟩
  have ht : 0 < ∑ j, (b j)^2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_pos hp⟩
  have hh : ∑ j, (b j)^2 < ∑ j, b j := Finset.sum_lt_sum
    (fun j _ => by nlinarith [hl j,hu j]) ⟨i,Finset.mem_univ _,by nlinarith [hu i]⟩
  exact ⟨div_pos ht hs, (div_lt_one hs).2 hh⟩

theorem q_identity (a : Spectrum n) (h : 0 < s₀) :
    q a s₀/s₀ * (∑ i, p a i s₀) = ∑ i, (p a i s₀)^2 := by
  have hm := mean_pos a h.le
  have hp : 0 < ∑ i, p a i s₀ :=
    pos_of_mul_pos_left (show 0 < (∑ i,p a i s₀)*(n:ℝ)⁻¹ by simpa [mean,div_eq_mul_inv] using hm)
      (inv_nonneg.mpr (dim a).le)
  have ht (i : Fin n) : s₀*a.eig i/(1+s₀*a.eig i) = s₀*p a i s₀ := by unfold p; ring
  simp only [q,ht,mul_pow,← Finset.mul_sum]
  field_simp

theorem profile_bound (a : Spectrum n) (h : 0 < s₀) (i : Fin n)
    {u : ℝ} (hu : u ∈ Icc 0 s₀) : profile a s₀ i u ≤ 1 + q a s₀ := by
  let r := (1+u*a.eig i)/(1+s₀*a.eig i)
  have hr : 0 < r := div_pos (den a hu.1 i) (den a h.le i)
  have hr' : r ≤ 1 := (div_le_one (den a h.le i)).2
    (add_le_add_right (mul_le_mul_of_nonneg_right hu.2 (a.nonneg i)) _)
  have hq := (q_bounds a h).1
  have hh : q a s₀/s₀*(s₀-u) ≤ q a s₀ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ h]
    nlinarith [hu.1]
  have hp := sub_nonneg.mpr hu.2
  exact (mul_le_of_le_one_left (show 0 ≤ r+q a s₀/s₀*(s₀-u) by positivity) hr').trans
    (add_le_add hr' hh)

theorem profile_prime (a : Spectrum n) (h : 0 < s₀) (i : Fin n)
    {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (profile a s₀ i) (2*p a i u*profile a s₀ i u - q a s₀/s₀) u := by
  have hd := hasDerivAt_id' u
  have hr := (((hd.mul_const (a.eig i)).const_add 1).div_const (1+s₀*a.eig i))
  convert hr.mul (hr.add ((hd.const_sub s₀).const_mul (q a s₀/s₀))) using 1
  · rfl
  simp only [Pi.add_apply,profile,p]
  have heig := a.nonneg i
  field_simp
  ring

theorem noise_identity (a : Spectrum n) (h : 0 < s₀) (s : ℝ → ℝ) {t : ℝ} (hu : 0 ≤ s t) :
    noise (star a s) (trajectory a s₀ s) t = (q a s₀/s₀)/mean a (s t) := by
  let c := q a s₀/s₀
  have hm := mean_pos a hu
  have hn := dim a
  have hi (i : Fin n) : (star a s i t)^2 * trajectory a s₀ s i t =
      ((p a i s₀)^2 - c*p a i s₀ + c*p a i (s t)) * ((mean a (s t))^2)⁻¹ := by
    unfold star trajectory profile c p
    have heig := a.nonneg i
    field_simp
    ring
  unfold noise
  simp only [hi,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [show c*(∑ i,p a i s₀) = _ from q_identity a h,sub_self,zero_add,
    ← show n*mean a (s t) = ∑ i,p a i (s t) from mul_div_cancel₀ _ hn.ne']
  unfold c
  field_simp

theorem trajectory_solves (h : Schedule a L s₀ s) (hs : 0 < s₀) :
    Solution L (star a s) (trajectory a s₀ s) := by
  constructor
  · intro i
    simp [trajectory,profile,h.start,div_self (den a hs.le i).ne']
  · intro i t ht
    exact (profile_prime a hs i (h.nonneg t ht)).continuousAt.comp_continuousWithinAt (h.cont t ht)
  · intro i t ht
    have hp := h.nonneg _ (Ioo_subset_Icc_self ht)
    convert (profile_prime a hs i hp).comp t (h.ode t ht) using 1
    · rfl
    rw [noise_identity a hs s hp]
    unfold star trajectory
    ring

/-- Theorem 4 for trace-normalized spectra, allowing all real controls
admitting classical solutions, with no regularity assumption on the controls. -/
theorem continuous_control (hL : 0 < L) (hs : 0 < s₀) (hstart : spent a s₀ = L)
    (h : Schedule a L s₀ s) :
    s L = 0 ∧ Solution L (star a s) (trajectory a s₀ s) ∧
    (∀ t ∈ Icc 0 L, potential a s (trajectory a s₀ s) t = mean a s₀) ∧
    terminal a (trajectory a s₀ s) L = mean a s₀ ∧
    (∀ g v, Solution L g v → mean a s₀ ≤ terminal a v L) ∧
    (∀ v, Solution L (star a s) v → ∀ i, ∀ t ∈ Icc 0 L,
      v i t = trajectory a s₀ s i t ∧ v i t ≤ 1 + q a s₀) ∧
    0 < q a s₀ ∧ 1 + q a s₀ < 2 := by
  have hk := trajectory_solves h hs
  refine ⟨h.finish hL hstart, hk,fun _ ht => conservation h hk ht,?_,
    fun _ _ k => optimality h k hL hstart,?_,(q_bounds a hs).1,by linarith [(q_bounds a hs).2]⟩
  · rw [← potential_end h hL hstart]
    exact conservation h hk (right_mem_Icc.mpr hL.le)
  · intro v hv i t ht
    have hh := hv.unique hk (dim a)
      (fun u hu => (star_bounds h u (Ioo_subset_Icc_self hu)).1) i ht
    exact ⟨hh,hh.le.trans (profile_bound a hs i (h.bounds hs hstart ht))⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Control

/-! ## Tracking -/

/-! ## Tracking -/

namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage
variable {n : ℕ}

def level (x : ℝ) : ℤ := ⌊Real.log x / Real.log 2⌋

theorem one_bit {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (hu : y < 2*x) :
    level y - level x = 0 ∨ level y - level x = 1 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : level x ≤ level y :=
    Int.floor_mono (div_le_div_of_nonneg_right (Real.log_le_log hx h) hl.le)
  have hb : level y ≤ level x + 1 := by
    unfold level
    rw [← Int.floor_add_one]
    apply Int.floor_mono
    rw [← div_self hl.ne', ← add_div]
    apply div_le_div_of_nonneg_right _ hl.le
    rw [add_comm, ← Real.log_mul (by norm_num) hx.ne']
    exact Real.log_le_log (hx.trans_le h) hu.le
  omega

def weight (x : Fin n → ℝ) (s : ℝ) (i : Fin n) := x i/(1+s*x i)
def avg (w : Fin n → ℝ) := (∑ i, w i) / n
def gap (x : Fin n → ℝ) (s t : ℝ) :=
  avg (fun i => Real.log ((1+s*x i)/(1+t*x i)))

/-- A step in diagonal coordinates. The effective rank bound is written without
a maximum, and only the weaker unrounded threshold is needed. b is log B₁. -/
structure Step (x : Fin n → ℝ) (s t e b : ℝ) : Prop where
  dim : 0 < (n : ℝ)
  eig : ∀ i, 0 ≤ x i
  stop : 0 ≤ t
  dec : t < s
  err : 0 < e
  small : e ≤ 1/20
  size : 0 < b
  pos : 0 < avg (weight x s)
  rank : ∀ i, 4*b/e * weight x s i ≤ ∑ j, weight x s j
  rate : gap x s t ≤ 2*(1-8*e)*b/n

variable {x : Fin n → ℝ} {s t e b : ℝ} (h : Step x s t e b)
include h

theorem Step.basic (i : Fin n) :
    0 ≤ weight x s i ∧ weight x s i ≤ weight x t i ∧
    weight x t i - weight x s i = (s-t)*weight x s i*weight x t i ∧
    (s-t)*weight x s i ≤ Real.log ((1+s*x i)/(1+t*x i)) := by
  have hx := h.eig i
  have ht := h.stop
  have hs := ht.trans h.dec.le
  have ha : 0 < 1+s*x i := by positivity
  have hc : 0 < 1+t*x i := by positivity
  unfold weight
  refine ⟨by positivity,div_le_div_of_nonneg_left hx hc
    (by nlinarith [h.dec]),by field_simp; ring,?_⟩
  have hl := Real.log_le_sub_one_of_pos (div_pos hc ha)
  rw [Real.log_div hc.ne' ha.ne'] at hl
  rw [Real.log_div ha.ne' hc.ne']
  calc
    _ = 1-(1+t*x i)/(1+s*x i) := by field_simp; ring
    _ ≤ _ := by linarith

theorem Step.lower : (s-t)*avg (weight x s) ≤ gap x s t := by
  unfold gap avg
  rw [← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => (h.basic i).2.2.2)) h.dim.le

theorem Step.delta (i : Fin n) : (s-t)*weight x s i ≤ e/2 := by
  have hb := h.size
  have he := h.err
  have hn := h.dim
  have hr : 4*b/e * weight x s i ≤ avg (weight x s)*n := by
    rw [avg, div_mul_cancel₀ _ hn.ne']
    exact h.rank i
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*b/e)
  calc
    _ = (s-t)*(4*b/e * weight x s i) := by ring
    _ ≤ (s-t)*(avg (weight x s)*n) :=
      mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h.dec.le)
    _ ≤ 2*(1-8*e)*b := by
      rw [← mul_assoc]
      exact (le_div_iff₀ hn).mp (h.lower.trans h.rate)
    _ ≤ _ := by field_simp; nlinarith [mul_pos he hb]

theorem Step.mean_bounds :
    avg (weight x s) ≤ avg (weight x t) ∧
    avg (weight x t) ≤ avg (weight x s)/(1-e/2) ∧
    avg (weight x s)/(1-e/2) < 2*avg (weight x s) := by
  have hd : 0 < 1-e/2 := by linarith [h.small]
  refine ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ =>
    (h.basic i).2.1)) h.dim.le,?_,?_⟩
  · rw [le_div_iff₀ hd,avg,avg,div_mul_eq_mul_div,Finset.sum_mul]
    apply div_le_div_of_nonneg_right _ h.dim.le
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨ha,hm,hi,_⟩ := h.basic i
    linarith [mul_le_mul_of_nonneg_right (h.delta i) (ha.trans hm)]
  · rw [div_lt_iff₀ hd]
    nlinarith [h.pos,h.small]

theorem Step.resolvent (i : Fin n) :
    weight x t i - weight x s i ≤ (1+e)*gap x s t / avg (weight x t)*(weight x t i)^2 := by
  obtain ⟨ha,hm,hi,_⟩ := h.basic i
  obtain ⟨hg,hk,_⟩ := h.mean_bounds
  have he := h.err
  have ht := h.pos.trans_le hg
  have hd := sub_pos.mpr h.dec
  have hu : s-t ≤ (1+e)*gap x s t / avg (weight x t) := by
    rw [le_div_iff₀ ht]
    apply le_trans _ (mul_le_mul_of_nonneg_left h.lower (by positivity : 0 ≤ 1+e))
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hd.le
    apply hk.trans
    rw [div_le_iff₀ (by linarith [h.small] : 0 < 1-e/2)]
    have hh : 1 ≤ (1+e)*(1-e/2) := by nlinarith [h.small]
    linarith [mul_le_mul_of_nonneg_left hh h.pos.le]
  rw [hi,mul_assoc,sq]
  exact mul_le_mul hu (mul_le_mul_of_nonneg_right hm (ha.trans hm))
    (mul_nonneg ha (ha.trans hm)) (hd.le.trans hu)

theorem Step.tracking :
    level (avg (weight x t)) - level (avg (weight x s)) = 0 ∨
    level (avg (weight x t)) - level (avg (weight x s)) = 1 :=
  one_bit h.pos h.mean_bounds.1 (h.mean_bounds.2.1.trans_lt h.mean_bounds.2.2)

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage

/-! ## Descent -/

namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage
variable {n : ℕ}

theorem bracket {e θ : ℝ} (he : 0 < e) (hu : e ≤ 1/20)
    (hθ : 0 ≤ θ) (ht : θ ≤ e/10) :
    (1+e)-2*(1-θ)*(1+3*e)+(1-θ)^2*(1+2*e) ≤ -2.8*e + 0.6*e^2 ∧
    -2.8*e + 0.6*e^2 < 0 := by
  have hh : (1-θ)^2 ≤ 1 := by nlinarith
  constructor
  · linarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1+2*e),
      mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 1+3*e)]
  · nlinarith

theorem threshold {e b : ℝ} (he : 0 < e) (hu : e ≤ 1/20) (hb : 0 < b) :
    (1+3*e)*Real.sqrt (2*(1-8*e)*b) ≤ Real.sqrt (2*(1-e)*b) := by
  have hp : 0 < 1-8*e := by linarith
  have hq : 0 < 1-e := by linarith
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hh : (1+3*e)^2*(1-8*e) ≤ 1-e := by nlinarith [pow_pos he 3]
  linarith [mul_le_mul_of_nonneg_right hh hb.le]

def energy (w r : Fin n → ℝ) := avg (fun i => w i*(r i)^2)
def norm (w r : Fin n → ℝ) := Real.sqrt (∑ i, (w i*r i)^2)
def rho (w r : Fin n → ℝ) := (norm w r)^2/(n*avg w)
def xi (w r z : Fin n → ℝ) := (∑ i, w i*r i*z i) / norm w r
def beta (w r : Fin n → ℝ) (D : ℝ) := Real.sqrt (n*D/avg w*rho w r)

theorem expand (w r z : Fin n → ℝ) (a : ℝ) :
    energy w (fun i => r i-a*z i) - energy w r =
      -2*a*((∑ i, w i*r i*z i) / n) + a^2*energy w z := by
  unfold energy avg
  rw [← sub_div,← mul_div_assoc,← mul_div_assoc,← add_div]
  congr 1
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

variable {x : Fin n → ℝ} {s t e b : ℝ} (h : Step x s t e b)
include h

theorem Step.energy_growth (r : Fin n → ℝ) :
    energy (weight x t) r - energy (weight x s) r ≤ (1+e)*gap x s t*rho (weight x t) r := by
  have hn := h.dim
  have hm := h.pos.trans_le h.mean_bounds.1
  unfold energy avg rho norm
  rw [← sub_div,← Finset.sum_sub_distrib,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  calc
    _ ≤ ((1+e)*gap x s t/avg (weight x t)*(∑ i, (weight x t i*r i)^2))/n := by
      apply div_le_div_of_nonneg_right _ hn.le
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul,mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.resolvent i) (sq_nonneg _)
    _ = _ := by field_simp

theorem Step.active (r z : Fin n → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) (ht : θ ≤ e/10)
    (h1 : Real.sqrt (2*(1-e)*b) ≤ xi (weight x t) r z)
    (h2 : energy (weight x t) z / avg (weight x t) ≤ 1+2*e) :
    let w := weight x t
    let D := 2*(1-8*e)*b/n
    let a := (1-θ)*beta w r D
    energy w (fun i => r i-a*(z i/Real.sqrt n)) - energy (weight x s) r ≤
      D*rho w r*(-2.8*e+0.6*e^2) ∧ D*rho w r*(-2.8*e+0.6*e^2) < 0 := by
  let w := weight x t
  let D := 2*(1-8*e)*b/n
  let F := Real.sqrt (2*(1-8*e)*b)
  let A := F*norm w r/(n*avg w)
  have hn := h.dim
  have hm : 0 < avg w := h.pos.trans_le h.mean_bounds.1
  have hb := h.size
  have he := h.err
  have hs := h.small
  have hp : 0 < 1-8*e := by linarith
  have hf : 0 < F := by unfold F; positivity
  have hf2 : F^2 = 2*(1-8*e)*b := Real.sq_sqrt (by positivity)
  have hx : (1+3*e)*F ≤ xi w r z := (threshold he hs hb).trans h1
  have hr : 0 < norm w r := by
    apply lt_of_le_of_ne (Real.sqrt_nonneg _)
    intro hh
    change 0 = norm w r at hh
    unfold xi at hx
    rw [← hh,div_zero] at hx
    exact (by positivity : 0 < (1+3*e)*F).not_ge hx
  have ha : 0 < A := by unfold A; positivity
  have hD : 0 < D := by unfold D; positivity
  have hρ : 0 < rho w r := by unfold rho; positivity
  have hT : 0 < 1-θ := by linarith
  have ha2 : A^2*avg w = D*rho w r := by
    unfold A D rho
    rw [div_pow,mul_pow,hf2]
    field_simp
  have hab : beta w r D = A*Real.sqrt n := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity : 0 < A*Real.sqrt n)).mpr
    rw [← sq,mul_pow,Real.sq_sqrt hn.le]
    field_simp
    nlinarith [ha2]
  have ha1 : A*(1+3*e)*avg w ≤ (∑ i, w i*r i*z i)/n := by
    rw [le_div_iff₀ hn]
    calc
      _ = (1+3*e)*F*norm w r := by unfold A; field_simp
      _ ≤ _ := (le_div_iff₀ hr).mp hx
  have ha3 : energy w z ≤ (1+2*e)*avg w := (div_le_iff₀ hm).mp h2
  have hu : energy w r - energy (weight x s) r ≤ (1+e)*D*rho w r :=
    (h.energy_growth r).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.rate (by positivity)) hρ.le)
  obtain ⟨hk,hl⟩ := bracket he hs hθ ht
  refine ⟨?_,mul_neg_of_pos_of_neg (mul_pos hD hρ) hl⟩
  change energy w (fun i => r i-(1-θ)*beta w r D*(z i/Real.sqrt n))
      - energy (weight x s) r ≤ D*rho w r*_
  rw [hab,show (fun i => r i-(1-θ)*(A*Real.sqrt n)*(z i/Real.sqrt n)) =
    (fun i => r i-(1-θ)*A*z i) by funext i; field_simp]
  apply le_trans _ (mul_le_mul_of_nonneg_left hk (mul_pos hD hρ).le)
  rw [← ha2]
  have hu' : energy w r - energy (weight x s) r ≤ (1+e)*(A^2*avg w) := by
    rw [ha2,← mul_assoc]; exact hu
  linarith [expand w r z ((1-θ)*A),
    mul_le_mul_of_nonneg_left ha1 (by positivity : 0 ≤ (1-θ)*A),
    mul_le_mul_of_nonneg_left ha3 (sq_nonneg ((1-θ)*A))]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage

/-! ## Scale -/

/-! ## Scale -/

open Real
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage

variable {a p e L n d D R y B : ℝ}

def power (x : ℝ) := (2:ℝ)^level x
theorem power_pos (x : ℝ) : 0 < power x := by unfold power; positivity

theorem dyadic (ha : 0 < a) : power a ≤ a ∧ a < 2*power a := by
  have h := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hl := (le_div_iff₀ h).mp (Int.floor_le (Real.log a / Real.log 2))
  have hu := (div_lt_iff₀ h).mp (Int.lt_floor_add_one (Real.log a / Real.log 2))
  unfold power level
  rw [← Real.log_le_log_iff (by positivity) ha,← Real.log_lt_log_iff ha (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_zpow]
  exact ⟨hl,by linarith⟩

def reference (D p e n L d : ℝ) :=
  Real.sqrt (e/(10*n^2*L)*(power D/power p)*n*d)

theorem reference_pos (he : 0 < e) (hn : 0 < n) (hL : 0 < L) (hd : 0 < d) :
    0 < reference D p e n L d := by
  have := power_pos p
  have := power_pos D
  unfold reference; positivity

theorem reference_bounds (he : 0 < e) (hn : 0 < n) (hL : 0 < L) (hd : 0 < d)
    (hD : 0 < D) (hp : 0 < p) :
    e*D/(20*n^2*L) ≤ (reference D p e n L d)^2*p/(n*d) ∧
    (reference D p e n L d)^2*p/(n*d) ≤ e*D/(5*n^2*L) := by
  have h₁ := power_pos p
  have h₂ := power_pos D
  rw [reference,Real.sq_sqrt (by positivity)]
  have hl := mul_le_mul (dyadic hp).1 (dyadic hD).2.le hD.le hp.le
  have hu := mul_le_mul (dyadic hp).2.le (dyadic hD).1 h₂.le (by positivity)
  constructor <;> field_simp <;> nlinarith

def symbol (e a y : ℝ) := ⌊Real.log (y/a)/Real.log (1+e/10)⌋₊
def decode (e a : ℝ) (q : ℕ) := a*(1+e/10)^q

theorem quantize (he : 0 < e) (ha : 0 < a) (hy : a ≤ y)
    (hB : (y/a)^2 ≤ B) :
    symbol e a y ≤ ⌊Real.log B/(2*Real.log (1+e/10))⌋₊ ∧
    ∃ θ, 0 ≤ θ ∧ θ ≤ e/10 ∧ decode e a (symbol e a y) = (1-θ)*y := by
  have hy' := ha.trans_le hy
  have hg : 1 < 1+e/10 := by linarith
  have hl := Real.log_pos hg
  have hv : 1 ≤ y/a := (one_le_div ha).mpr hy
  have hn := Real.log_nonneg hv
  have hi : 0 < y/a := by positivity
  let q := symbol e a y
  have hq : (q:ℝ) ≤ Real.log (y/a)/Real.log (1+e/10) :=
    Nat.floor_le (by positivity)
  have hr : Real.log (y/a)/Real.log (1+e/10) < q+1 := Nat.lt_floor_add_one _
  have hs : (1+e/10)^q ≤ y/a := by
    rw [← Real.log_le_log_iff (by positivity) hi,Real.log_pow]
    exact (le_div_iff₀ hl).mp hq
  have ht : y/a < (1+e/10)^q*(1+e/10) := by
    rw [← Real.log_lt_log_iff hi (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    linarith [(div_lt_iff₀ hl).mp hr]
  have hu : decode e a q ≤ y := by rw [decode,mul_comm]; exact (le_div_iff₀ ha).mp hs
  have hw : y < decode e a q*(1+e/10) := by
    rw [decode]; convert (div_lt_iff₀ ha).mp ht using 1; ring
  constructor
  · apply Nat.floor_mono
    have h₁ := Real.log_le_log (by positivity) hB
    rw [Real.log_pow,Nat.cast_ofNat] at h₁
    rw [div_le_div_iff₀ hl (by positivity),← mul_assoc,mul_comm _ (2:ℝ)]
    exact mul_le_mul_of_nonneg_right h₁ hl.le
  refine ⟨1-decode e a q/y,sub_nonneg.mpr ((div_le_one hy').mpr hu),?_,?_⟩
  · rw [sub_le_comm,le_div_iff₀ hy']
    nlinarith [mul_le_mul_of_nonneg_left hu he.le]
  · field_simp;ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage

/-! ## Shortcut -/

open Real
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage
variable {n : ℕ} {x : Fin n → ℝ} {s t e b L D B : ℝ} (h : Step x s t e b)
include h

def stride (e b : ℝ) (n : ℕ) := 2*(1-8*e)*b/n

theorem Step.stride_pos : 0 < stride e b n := by
  have := h.size
  have := h.dim
  have hp : 0 < 1-8*e := by linarith [h.small]
  unfold stride; positivity

theorem Step.beta_scale (r : Fin n → ℝ) :
    beta (weight x t) r (stride e b n)^2 * avg (weight x t)/(n*stride e b n) =
      rho (weight x t) r := by
  have hn := h.dim
  have hd := h.stride_pos
  have hp := h.pos.trans_le h.mean_bounds.1
  have hs : 0 ≤ rho (weight x t) r := by unfold rho; positivity
  rw [beta,Real.sq_sqrt (by positivity)]
  field_simp

theorem Step.shortcut (r : Fin n → ℝ) (hL : 0 < L) (hD : 0 < D)
    (ha : beta (weight x t) r (stride e b n) <
      reference D (avg (weight x t)) e n L (stride e b n)) :
    energy (weight x t) r - energy (weight x s) r ≤
      e/(4*(n:ℝ)^2*L)*gap x s t*D := by
  have hn := h.dim
  have hd := h.stride_pos
  have hp := h.pos.trans_le h.mean_bounds.1
  have he := h.err
  have hg : 0 ≤ gap x s t :=
    (mul_nonneg (sub_nonneg.mpr h.dec.le) h.pos.le).trans h.lower
  have hh : rho (weight x t) r ≤ e*D/(5*(n:ℝ)^2*L) := by
    rw [← h.beta_scale]
    refine le_trans ?_ (reference_bounds he hn hL hd hD hp).2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) ha.le _) hp.le) (by positivity)
  calc
    _ ≤ _ := h.energy_growth r
    _ ≤ (1+e)*gap x s t*(e*D/(5*(n:ℝ)^2*L)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ 5/4*gap x s t*(e*D/(5*(n:ℝ)^2*L)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [h.small]) hg)
        (by positivity)
    _ = _ := by ring

theorem Step.rho_bound (r : Fin n → ℝ)
    (hr : ∀ i, 4*b/e * weight x t i ≤ ∑ j, weight x t j) :
    rho (weight x t) r ≤ e/(4*b)*n*energy (weight x t) r := by
  have hn := h.dim
  have he := h.err
  have hb := h.size
  have hp := h.pos.trans_le h.mean_bounds.1
  rw [rho,div_le_iff₀ (by positivity),norm,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  have hav : (n:ℝ)*avg (weight x t) = ∑ j, weight x t j := by unfold avg;field_simp
  rw [hav,energy,avg,mul_assoc (e/(4*b)),mul_div_cancel₀ _ hn.ne',Finset.mul_sum (a:=e/(4*b)),Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hv := (h.basic i).1.trans (h.basic i).2.1
  have hh : weight x t i ≤ e/(4*b) * ∑ j, weight x t j := by
    have hx := hr i
    field_simp at hx ⊢
    nlinarith
  calc
    _ = weight x t i * (weight x t i * (r i)^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hh (by positivity :
      0 ≤ weight x t i * (r i)^2)).trans_eq (by ring)

theorem Step.encoded (r : Fin n → ℝ) (hL : 0 < L) (hD : 0 < D)
    (ha : reference D (avg (weight x t)) e n L (stride e b n) ≤
      beta (weight x t) r (stride e b n))
    (hB : rho (weight x t) r ≤ B * (e*D/(20*(n:ℝ)^2*L))) :
    let w := weight x t
    let a := reference D (avg w) e n L (stride e b n)
    let q := symbol e a (beta w r (stride e b n))
    q ≤ ⌊Real.log B/(2*Real.log (1+e/10))⌋₊ ∧
    ∀ z, Real.sqrt (2*(1-e)*b) ≤ xi w r z → energy w z / avg w ≤ 1+2*e →
      energy w (fun i => r i-decode e a q*(z i/Real.sqrt n)) < energy (weight x s) r := by
  have hn := h.dim
  have hd := h.stride_pos
  have hp := h.pos.trans_le h.mean_bounds.1
  have he := h.err
  have hv := reference_pos (D:=D) (p:=avg (weight x t)) he hn hL hd
  have hb : 0 ≤ B := by
    by_contra! hq
    have hh : 0 ≤ rho (weight x t) r := by unfold rho;positivity
    exact (hh.trans hB).not_gt (mul_neg_of_neg_of_pos hq (by positivity))
  have ht : (beta (weight x t) r (stride e b n) /
      reference D (avg (weight x t)) e n L (stride e b n))^2 ≤ B := by
    have hu := hB.trans (mul_le_mul_of_nonneg_left (reference_bounds he hn hL hd hD hp).1 hb)
    rw [←h.beta_scale] at hu
    rw [div_pow,div_le_iff₀ (by positivity)]
    field_simp at hu
    linarith
  obtain ⟨hq,θ,hθ,ht',heq⟩ := quantize he hv ha ht
  refine ⟨hq,fun z h₁ h₂ => ?_⟩
  rw [heq]
  obtain ⟨ha',hb'⟩ := h.active r z θ hθ ht' h₁ h₂
  exact sub_neg.mp (ha'.trans_lt hb')

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage
