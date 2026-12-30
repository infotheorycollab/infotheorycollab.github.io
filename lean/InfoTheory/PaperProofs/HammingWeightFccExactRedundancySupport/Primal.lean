module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.SDP

/-! # Interpolation and compact primal lower bound for the SDP -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Finset Matrix
open scoped Topology
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
variable {m N : ℕ} {a d r : ℝ}
def residual (a d : ℝ) {m : ℕ} (i j : Fin m) :=
  a*(d-2*max a |lag a i j|)/4

theorem two_tents (ha : 0 < a) (hr : r ∈ Set.Icc 0 1) (h : ℕ) (i j : Fin m) :
    tent a (a*(h+r)-lag a i j) =
      (if i.val=j.val+h then a*(1-r) else 0) +
      (if i.val=j.val+(h+1) then a*r else 0) := by
  rcases hr with ⟨hr,hr'⟩
  have he : a*(h+r)-lag a i j = a*((h:ℝ)+j.val-i.val+r) := by unfold lag;ring
  rw [tent,he,abs_mul,abs_of_pos ha]
  rcases lt_trichotomy i.val (j.val+h) with hl|hl|hl
  · have hh : (i.val:ℝ)+1 ≤ (j.val:ℝ)+h := by exact_mod_cast hl
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    have h1 : 1 ≤ |(h:ℝ)+j.val-i.val+r| := by apply le_trans _ (le_abs_self _);linarith
    rw [max_eq_right (sub_nonpos.mpr (le_mul_of_one_le_right ha.le h1)),zero_add]
  · rw [ite_eq_left hl,ite_eq_right (by omega),hl,Nat.cast_add,add_zero]
    rw [abs_of_nonneg (by linarith),max_eq_left (by nlinarith)]
    ring
  · by_cases hh : i.val = j.val+(h+1)
    · rw [ite_eq_right (by omega),ite_eq_left hh,hh,Nat.cast_add,Nat.cast_add,Nat.cast_one,zero_add]
      rw [abs_of_nonpos (by linarith),max_eq_left (by nlinarith)]
      ring
    · have he : (j.val:ℝ)+h+2 ≤ i.val := by exact_mod_cast (show j.val+h+2 ≤ i.val by omega)
      rw [ite_eq_right (by omega),ite_eq_right hh]
      have h1 : 1 ≤ |(h:ℝ)+j.val-i.val+r| := by apply le_trans _ (neg_le_abs _);linarith
      rw [max_eq_right (sub_nonpos.mpr (le_mul_of_one_le_right ha.le h1)),zero_add]

theorem offset_sum (c : ℝ) (m h : ℕ) :
    (∑ i : Fin m, ∑ j : Fin m, if i.val=j.val+h then c else 0) = (m-h:ℕ)*c := by
  rw [sum_comm]
  have h1 (j : Fin m) : (∑ i : Fin m, if i.val=j.val+h then c else 0) =
      if j.val+h < m then c else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i = j.val+h then c else 0)]
    simp [sum_ite_eq']
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j+h<m then c else 0)]
  have he : (range m).filter (fun j => j+h<m) = range (m-h) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul]

theorem res_sum (ha : 0 < a) (d t : ℝ) (m h : ℕ) :
    (∑ i : Fin m, ∑ j : Fin m, residual a d i j *
      (if i.val=j.val+h then a*t else 0)) =
    t*((m-h:ℕ)*a^2*(d-2*max a (a*h))/4) := by
  let c := a^2*(d-2*max a (a*h))/4*t
  have he (i j : Fin m) : residual a d i j * (if i.val=j.val+h then a*t else 0) =
      if i.val=j.val+h then c else 0 := by
    split
    · rename_i hh
      rw [residual,lag,hh,Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (by positivity)]
      unfold c;ring
    · rw [mul_zero]
  simp only [he,offset_sum,c]
  ring

theorem res_mix (ha : 0 < a) (hr : r ∈ Set.Icc 0 1) (d : ℝ) (m h : ℕ) :
    mix a (residual (m := m) a d) (a*(h+r)) =
      (1-r)*((m-h:ℕ)*a^2*(d-2*max a (a*h))/4) +
      r*((m-(h+1):ℕ)*a^2*(d-2*max a (a*(h+1)))/4) := by
  have hs (i j : Fin m) : residual a d i j = residual a d j i := by
    unfold residual lag
    rw [abs_mul,abs_mul,abs_sub_comm]
  have he (x : ℝ) : (∑ i : Fin m, ∑ j : Fin m, residual a d i j * tent a (x-(-lag a i j))) =
      ∑ i : Fin m, ∑ j : Fin m, residual a d i j * tent a (x-lag a i j) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [hs j i,show -lag a j i = lag a i j by unfold lag;ring]
  have hq (x : ℝ) (i j : Fin m) : residual a d i j * profile a (lag a i j) x =
      1/2*(residual a d i j * tent a (x-lag a i j) +
        residual a d i j * tent a (x-(-lag a i j))) := by unfold profile;ring
  simp only [mix,hq,← mul_sum,sum_add_distrib,he]
  rw [show ∀ x : ℝ, 1/2*(x+x) = x by intro;ring]
  simp only [two_tents ha hr,mul_add (residual _ _ _ _),sum_add_distrib,res_sum ha,Nat.cast_add,Nat.cast_one]

theorem knot (ha : 0 < a) (hm : (m:ℝ)*a^2 = 1) (hw : 2 ≤ a*m)
    (hd : d ≤ 4) (h : ℕ) :
    (d-2*a)/4 - a*h/2 ≤ (m-h:ℕ)*a^2*(d-2*max a (a*h))/4 := by
  by_cases hz : h = 0
  · subst h
    rw [Nat.sub_zero,Nat.cast_zero,mul_zero,max_eq_left ha.le,hm]
    linarith
  have hh : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  rw [max_eq_right (le_mul_of_one_le_right ha.le hh)]
  by_cases hu : h ≤ m
  · rw [Nat.cast_sub hu,sub_mul,hm]
    have hx : a*h*(d-2*a*h) ≤ 2 := by
      nlinarith [sq_nonneg (a*h-1),mul_le_mul_of_nonneg_left hd (show 0 ≤ a*h by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hx ha.le]
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
    have hh' : (m:ℝ) ≤ h := by exact_mod_cast (show m ≤ h by omega)
    linarith [mul_le_mul_of_nonneg_left hh' ha.le]

theorem res_lower (ha : 0 < a) (hm : (m:ℝ)*a^2 = 1) (hw : 2 ≤ a*m)
    (hd : d ≤ 4) (x : ℝ) :
    (d-2*a)/4 - |x|/2 ≤ mix a (residual (m := m) a d) x := by
  have he : mix a (residual (m := m) a d) x = mix a (residual (m := m) a d) |x| := by
    rcases le_total 0 x with hh|hh
    · rw [abs_of_nonneg hh]
    · rw [abs_of_nonpos hh,(mix_kernel a _).even]
  rw [he]
  let h := ⌊|x|/a⌋₊
  let r := |x|/a - h
  have hr : r ∈ Set.Icc 0 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)),by
      unfold r h; linarith [Nat.lt_floor_add_one (|x|/a)]⟩
  have hx : |x| = a*(h+r) := by unfold r;field_simp;ring
  rw [hx,res_mix ha hr]
  have hh := mul_le_mul_of_nonneg_left (knot ha hm hw hd h) (sub_nonneg.mpr hr.2)
  have hh' := mul_le_mul_of_nonneg_left (knot ha hm hw hd (h+1)) hr.1
  rw [Nat.cast_succ] at hh'
  linarith only [hh,hh']

theorem trigon_remainder {C : Matrix (Fin m) (Fin m) ℝ} (hc : C.PosSemidef)
    (ha : 0 < a) (hm : (m:ℝ)*a^2 = 1) (w : ℝ) :
    trigon a (fun i j => (if i=j then 1 else 0) - C i j) w ≤ 1 := by
  have h : 0 ≤ trigon a (fun i j => C i j) w := by
    apply trigon_pos
    intro z
    have hh := hc.dotProduct_mulVec_nonneg z
    simp only [star_trivial,dotProduct,mulVec,mul_sum,mul_left_comm (z _)] at hh
    exact hh
  have he : trigon a (fun i j : Fin m => if i=j then 1 else 0) w =
      m * spec (box a) w ^ 2 := by
    simp [trigon,ite_mul,harmonic,lag]
  have ht := (mul_le_mul_of_nonneg_left (tent_cap ha.le w) (Nat.cast_nonneg m)).trans hm.le
  rw [← he] at ht
  simpa only [trigon,sub_mul,sum_sub_distrib] using (sub_le_self _ h).trans ht

theorem primal_bdd : BddAbove {d | primal d} := by
  refine ⟨cost (tent 1),?_⟩
  rintro d ⟨_,g,G,h⟩
  exact weak h unit_tent

theorem primal_subset : {d | primalC d} ⊆ {d | primal d} := by
  rintro d ⟨hd,g,G,h,_⟩
  exact ⟨hd,g,G,h⟩

theorem primal_lower (hN : 10 ≤ N) : D N - 2/N ≤ sSup {d | primalC d} := by
  have hb := primal_bdd.mono primal_subset
  by_cases hd : 0 ≤ D N - 2/N
  · obtain ⟨h,C,hc,he⟩ := sdp_iff.mp (sdp_max hN)
    have hn : (10:ℝ) ≤ N := by exact_mod_cast hN
    have hp : (0:ℝ) < N := by linarith
    have ha : (0:ℝ) < 1/N := by positivity
    have hm : ((N^2:ℕ):ℝ)*(1/N)^2 = 1 := by push_cast;field_simp
    have hw : (2:ℝ) ≤ (1/N)*((N^2:ℕ):ℝ) := by push_cast;field_simp;linarith
    let Y := fun i j => (if i=j then 1 else 0) - C i j
    have hk := mix_kernel (1/N) Y
    apply le_csSup hb
    refine ⟨hd,_,_,⟨hk.toPair,hk.hat,trigon_remainder hc ha hm,?_⟩,hk.supp⟩
    intro x
    rw [show (2:ℝ)/N = 2*(1/N) by ring]
    apply (res_lower ha hm hw h.2 x).trans
    refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right ?_ (profile_pos _ _ _)
    have hh := he i j
    unfold ceiling at hh
    unfold residual Y
    linarith only [hh]
  · exact (not_le.mp hd).le.trans (le_csSup hb zero_primal)

theorem sandwich (hN : 10 ≤ N) :
    D N - 2/N ≤ sSup {d | primalC d} ∧
    sSup {d | primalC d} ≤ sSup {d | primal d} ∧
    sSup {d | primal d} ≤ sInf {d | dual d} ∧
    sInf {d | dual d} ≤ sInf {d | dualC d} ∧
    sInf {d | dualC d} ≤ D N := by
  refine ⟨primal_lower hN,csSup_le_csSup primal_bdd ⟨_,zero_primal⟩ primal_subset,
    weak_extrema dual_ne,csInf_le_csInf dual_lower dual_exists ?_,dual_upper hN⟩
  rintro _ ⟨f,F,h,rfl,_⟩
  exact ⟨f,F,h,rfl⟩

theorem extremal :
    Tendsto D atTop (𝓝 dStar) ∧
    sSup {d | primalC d} = dStar ∧ sSup {d | primal d} = dStar ∧
    sInf {d | dual d} = dStar ∧ sInf {d | dualC d} = dStar := by
  obtain ⟨_,hp,hw,hd,_⟩ := sandwich (N := 10) le_rfl
  have he : Tendsto (fun n : ℕ => (2:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto D atTop (𝓝 (sInf {d | dualC d})) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n : ℕ => sInf {d | dualC d}+2/n) atTop (𝓝 _) from
        by simpa using he.const_add (sInf {d | dualC d})) ?_ ?_
    · filter_upwards [eventually_ge_atTop 10] with n hn using dual_upper hn
    · filter_upwards [eventually_ge_atTop 10] with n hn
      linarith [primal_lower hn]
  have hh : sInf {d | dualC d} ≤ sSup {d | primalC d} := by
    apply le_of_tendsto (show Tendsto (fun n => D n - 2/n) atTop (𝓝 (sInf {d | dualC d}))
      from by simpa using hlim.sub he)
    filter_upwards [eventually_ge_atTop 10] with n hn using primal_lower hn
  rw [dStar,hlim.limUnder_eq]
  exact ⟨hlim,by linarith,by linarith,by linarith,rfl⟩
