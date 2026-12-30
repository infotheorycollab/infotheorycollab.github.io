import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Unit
import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Grouping
import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Limits

/-! # Uniform narrow-bin asymptotics and the matching endpoint of the LP curve -/
noncomputable section
open Finset Filter
open scoped Topology
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
open InfoTheory.PaperProofs.HammingWeightSquareRoot
open Signs Line
variable {N r T t : ℕ} {s d : ℝ}

def saving (c : Mode) (T t : ℕ) := (4*(t:ℝ)-rate c T t)/√((t:ℝ)*T)
def endSaving (c : Mode) (a : ℝ) := (4-curve c a)/√a

theorem rate_between (c : Mode) (hT : 0 < T) (t : ℕ) :
    Limit T t ≤ rate c T t ∧ rate c T t ≤ T * Limit 1 ((t+T-1)/T) := by
  obtain ⟨h,h',h''⟩ := finite_transfer hT t
  cases c <;> simp only [rate] <;> omega

theorem binned_distance (hT : 0 < T) {p : ℕ → Word r} (h : Chain T t p)
    {i j : ℕ} (he : i ≠ j) :
    2*(t:ℝ) ≤ T*|(i:ℝ)-j| + hammingDist (p (i*T)) (p (j*T)) := by
  have hh := h (i*T) (j*T) (by simpa [Nat.mul_div_cancel _ hT] using he)
  have hn : 2*t ≤ natDist (i*T) (j*T) + hammingDist (p (i*T)) (p (j*T)) := by omega
  have hd : (natDist (i*T) (j*T):ℝ) = T*|(i:ℝ)-j| := by
    rcases le_total i j with h|h
    · rw [natDist_eq_sub_of_le (Nat.mul_le_mul_right T h),
        Nat.cast_sub (Nat.mul_le_mul_right T h),
        abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
      push_cast;ring
    · rw [natDist_eq_sub_of_le_right (Nat.mul_le_mul_right T h),
        Nat.cast_sub (Nat.mul_le_mul_right T h),
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
      push_cast;ring
  rw [← hd];exact_mod_cast hn

theorem gram_of_saving (hT : 0 < T) (ht : 0 < t) (hs : 0 < s)
    (he : s^2*T = (t:ℝ)) (hd : d*(T*s) ≤ 4*(t:ℝ)-Limit T t) :
    GramBound s d (Limit T t) := by
  obtain ⟨p,hp⟩ := (stabilization hT t).2.2.1
  let u (i : ℕ) (c : Fin (Limit T t)) := if p (i*T) c then (1:ℝ) else -1
  have hu (i c) : Sign (u i c) := by unfold u;split <;>simp [Sign]
  have hbit (i : ℕ) : bit ∘ u i = p (i*T) := by
    funext c;cases h : p (i*T) c <;>norm_num [Function.comp_apply,bit,u,h]
  refine ⟨fun i c => u i c/(2*√t),fun i j => ?_⟩
  have hstep : (∑ c, u i c/(2*√t)*(u j c/(2*√t))) = Corr u i j / (4*t) := by
    rw [Corr,sum_div]
    apply sum_congr rfl
    intro c _
    rw [div_mul_div_comm,show 2*√(t:ℝ)*(2*√t) = 4*t by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg t)]]
  rw [hstep,bits_corr u hu,hbit,hbit,div_le_iff₀ (by positivity)]
  have heq : (2*|(i:ℝ)-j| / s - d)/(4*s) * (4*t) =
      2*T*|(i:ℝ)-j| - d*(T*s) := by
    rw [← he];field_simp
  rw [add_mul,heq]
  split
  · subst j;simp;linarith
  · linarith only [hd,binned_distance hT hp ‹i ≠ j›]

theorem saving_ub (hd : dStar < d) (c : Mode) :
    ∀ᶠ s : ℝ in atTop, ∀ t T : ℕ, 0 < T → 0 < t → s^2*T = (t:ℝ) →
      (4*(t:ℝ)-rate c T t)/(T*s) < d := by
  obtain ⟨N,hN,h⟩ := ((eventually_ge_atTop 10).and
    (extremal.1.eventually (gt_mem_nhds hd))).exists
  filter_upwards [converse hN h,eventually_gt_atTop 0] with s hs hs'
  intro t T hT ht he
  by_contra! hh
  rw [le_div_iff₀ (by positivity)] at hh
  exact hs _ (gram_of_saving hT ht hs' he
    (hh.trans (sub_le_sub_left (Nat.cast_le.mpr (rate_between c hT t).1) _)))

theorem star_pos : 0 < dStar := by
  obtain ⟨f,F,hf,_,he,_,hh⟩ := attainment
  rw [extremal.2.2.2.1] at hh
  linarith [hf.pos_moment]

theorem ratio_ceil (hT : 0 < T) (he : s^2*T = (t:ℝ)) :
    s^2 ≤ ((t+T-1)/T:ℕ) ∧ (((t+T-1)/T:ℕ):ℝ) < s^2+1 := by
  have h1 := Nat.mod_add_div (t+T-1) T
  have h2 := Nat.mod_lt (t+T-1) hT
  have h3 := Nat.cast_le (α := ℝ) |>.mpr (show t ≤ T*((t+T-1)/T) by omega)
  have h4 := Nat.cast_lt (α := ℝ) |>.mpr (show T*((t+T-1)/T) < t+T by omega)
  rw [Nat.cast_mul] at h3 h4
  rw [Nat.cast_add] at h4
  have hp : (0:ℝ) < T := by positivity
  constructor
  · apply le_of_mul_le_mul_right _ hp;linarith
  · apply lt_of_mul_lt_mul_right _ hp.le;linarith

theorem saving_lb (gap : HadamardGapInput) (hd : d < dStar) (c : Mode) :
    ∀ᶠ s : ℝ in atTop, ∀ t T : ℕ, 0 < T → s^2*T = (t:ℝ) →
      d < (4*(t:ℝ)-rate c T t)/(T*s) := by
  have hlim : Tendsto (fun n : ℕ => D n - 12/n) atTop (𝓝 dStar) := by
    simpa using extremal.1.sub (tendsto_const_div_atTop_nhds_zero_nat 12)
  obtain ⟨N,hN,h⟩ := ((eventually_ge_atTop 10).and (hlim.eventually
    (lt_mem_nhds (max_lt hd star_pos)))).exists
  let b := D N - 12/N
  have hb : d < b := (le_max_left _ _).trans_lt h
  have hb' : 0 < b := (le_max_right _ _).trans_lt h
  have hb4 : b ≤ 4 := by unfold b;linarith [sdp_upper hN,show (0:ℝ) ≤ 12/N by positivity]
  obtain ⟨n,hn⟩ := eventually_atTop.1 (exact_unit gap hN)
  filter_upwards [eventually_gt_atTop (5/(b-d)),eventually_gt_atTop (1:ℝ),
    eventually_gt_atTop (n:ℝ)] with s hs hs' hs''
  intro t T hT he
  let u := (t+T-1)/T
  obtain ⟨h1,h2⟩ := ratio_ceil hT he
  change s^2 ≤ (u:ℝ) at h1
  change (u:ℝ) < s^2+1 at h2
  have hu : n ≤ u := (Nat.cast_le (α := ℝ)).mp (by nlinarith)
  have hs0 : 0 < s := by linarith
  have hu1 : s ≤ √(u:ℝ) := (Real.le_sqrt hs0.le (Nat.cast_nonneg _)).mpr h1
  have hu2 : √(u:ℝ) ≤ u := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg u)]
  have hu3 : 0 ≤ 4*(u:ℝ)-b*√u := by nlinarith [Real.sqrt_nonneg (u:ℝ)]
  have hu4 := (Nat.cast_le (α := ℝ) |>.mpr (hn u hu)).trans_lt (Nat.ceil_lt_add_one hu3)
  have h5 := (div_lt_iff₀ (sub_pos.mpr hb)).mp hs
  have hh : (Limit 1 u:ℝ) < 4*s^2-d*s := by
    linarith only [h2,hu4,h5,mul_le_mul_of_nonneg_left hu1 hb'.le]
  have he' := (Nat.cast_le (α := ℝ) |>.mpr (rate_between c hT t).2)
  rw [Nat.cast_mul] at he'
  rw [lt_div_iff₀ (by positivity)]
  linarith only [he,he',mul_lt_mul_of_pos_left hh (show (0:ℝ) < T by positivity)]

theorem uniform_saving (gap : HadamardGapInput) (c : Mode) {b e : ℝ}
    (hb : b < dStar) (he : dStar < e) :
    ∀ᶠ s : ℝ in atTop, ∀ t T : ℕ, 0 < T → 0 < t → s^2*T = (t:ℝ) →
      b < saving c T t ∧ saving c T t < e := by
  filter_upwards [saving_ub he c,saving_lb gap hb c,eventually_gt_atTop 0] with s hu hl hs
  intro t T hT ht he
  have hh : √((t:ℝ)*T) = T*s := by
    rw [← he,show s^2*T*T = (T*s)^2 by ring,Real.sqrt_sq (by positivity)]
  simp only [saving,hh]
  exact ⟨hl _ _ hT he,hu _ _ hT ht he⟩

theorem sublinear (gap : HadamardGapInput) (c : Mode) (T : ℕ → ℕ)
    (hT : ∀ t, 0 < T t) (ht : Tendsto (fun t => (T t:ℝ)/t) atTop (𝓝 0)) :
    Tendsto (fun t => saving c (T t) t) atTop (𝓝 dStar) := by
  have ha : Tendsto (fun t => (T t:ℝ)/t) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
    filter_upwards [eventually_gt_atTop 0] with t hp
    have := hT t
    exact show (0:ℝ) < T t/(t:ℝ) by positivity
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_inv_nhdsGT_zero.comp ha)
  have h (b e : ℝ) (hb : b < dStar) (he : dStar < e) :
      ∀ᶠ t in atTop, b < saving c (T t) t ∧ saving c (T t) t < e := by
    filter_upwards [hs.eventually (uniform_saving gap c hb he),eventually_gt_atTop 0] with t ht hp
    apply ht _ _ (hT t) hp
    have hh : (0:ℝ) < T t := by exact_mod_cast hT t
    simp only [Function.comp_def,inv_div,Real.sq_sqrt (show 0 ≤ (t:ℝ)/T t by positivity),
      div_mul_cancel₀ _ hh.ne']
  exact tendsto_order.mpr ⟨fun b hb => (h b (dStar+1) hb (by linarith)).mono fun _ h => h.1,
    fun e he => (h (dStar-1) e (by linarith) he).mono fun _ h => h.2⟩

theorem proportional_saving (c : Mode) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℕ => saving c ⌊a*t⌋₊ t) atTop (𝓝 (endSaving c a)) := by
  have hh : Tendsto (fun t : ℕ => (⌊a*t⌋₊:ℝ)/t) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  apply (((curve_limit c ha).const_sub 4).div hh.sqrt (by positivity)).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hp : (0:ℝ) < t := by positivity
  have he : √((t:ℝ)*⌊a*t⌋₊) = t * √((⌊a*t⌋₊:ℝ)/t) := by
    rw [show (t:ℝ)*⌊a*t⌋₊ = (t:ℝ)^2*((⌊a*t⌋₊:ℝ)/t) by field_simp,
      Real.sqrt_mul (by positivity),Real.sqrt_sq hp.le]
  simp only [saving,he,scaledRate,Pi.div_apply]
  rw [show 4 - (rate c ⌊a*t⌋₊ t:ℝ)/t = (4*t - (rate c ⌊a*t⌋₊ t:ℝ))/t by field_simp,div_div]

theorem end_limit (gap : HadamardGapInput) (c : Mode) :
    Tendsto (endSaving c) (𝓝[>] 0) (𝓝 dStar) := by
  have h (b e : ℝ) (hb : b < dStar) (he : dStar < e) :
      ∀ᶠ a in 𝓝[>] (0:ℝ), b < endSaving c a ∧ endSaving c a < e := by
    obtain ⟨l,hbl,hl⟩ := exists_between hb
    obtain ⟨u,hu,hue⟩ := exists_between he
    obtain ⟨M,hM⟩ := eventually_atTop.1 (uniform_saving gap c hl hu)
    filter_upwards [self_mem_nhdsWithin,
      (Real.tendsto_sqrt_atTop.comp tendsto_inv_nhdsGT_zero).eventually
        (eventually_ge_atTop M)] with a ha hx
    change 0 < a at ha
    change M ≤ √(a⁻¹) at hx
    have hu' : ∀ᶠ t : ℕ in atTop, l < saving c ⌊a*t⌋₊ t ∧ saving c ⌊a*t⌋₊ t < u := by
      filter_upwards [eventually_gt_atTop 0,horizon_eventually (H := ⌈2/a⌉₊+1) ha
        (by push_cast;linarith [Nat.le_ceil (2/a)])] with t ht hT
      have hp : 0 < ⌊a*t⌋₊ := by omega
      have hp' : (0:ℝ) < ⌊a*t⌋₊ := by positivity
      have hq : a⁻¹ ≤ (t:ℝ)/⌊a*t⌋₊ := by
        rw [← one_div,div_le_div_iff₀ ha hp',one_mul,mul_comm]
        exact Nat.floor_le (by positivity)
      apply hM _ (hx.trans (Real.sqrt_le_sqrt hq)) _ _ hp ht
      rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hp'.ne']
    have hx' := proportional_saving c ha
    exact ⟨hbl.trans_le (ge_of_tendsto hx' (hu'.mono fun _ he => he.1.le)),
      lt_of_le_of_lt (le_of_tendsto hx' (hu'.mono fun _ he => he.2.le)) hue⟩
  exact tendsto_order.mpr ⟨fun b hb => (h b (dStar+1) hb (by linarith)).mono fun _ h => h.1,
    fun e he => (h (dStar-1) e (by linarith) he).mono fun _ h => h.2⟩

theorem end_loss (gap : HadamardGapInput) :
    Tendsto (fun a => (curve .bin a - curve .full a) / √a) (𝓝[>] 0) (𝓝 0) := by
  have hh := (end_limit gap .full).sub (end_limit gap .bin)
  rw [sub_self] at hh
  exact hh.congr' (Eventually.of_forall fun a => by unfold endSaving;ring)
