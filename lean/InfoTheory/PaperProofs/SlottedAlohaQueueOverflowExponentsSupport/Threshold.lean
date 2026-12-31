module
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Edge

/-! The equality example is in Regime B throughout. Its geometric heavy-traffic
ratio is still the common value 4/3 predicted by the two formulas. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Edge

open Set Real Filter Topology

variable {l : ℝ} (h0 : 0 < l) (h1 : l < 1/5)

theorem F_gt {u v : ℝ} (hmax : ∀ z ∈ F h0 h1, z.1 ≤ u) (_hv : 0 < v) :
    1 < u := by
  let x := (1-l)/(4*l)
  have hx : 1 < x := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have hx0 := zero_lt_one.trans hx
  have hp : P l x 1 = 0 := by unfold P x; field_simp; ring
  have hq : Q l x 1 ≤ 0 := by
    have hm : 0 < 1-l+l*x := by linarith [mul_pos h0 hx0]
    unfold Q; unfold P at hp
    linarith [mul_pos hm (sub_pos.mpr hx)]
  exact hx.trans_le (hmax (x,1)
    ⟨(domain h0 h1 hx0 one_pos).mpr hp.le,(face h0 h1 hx0 one_pos).mpr hq⟩)

theorem F_face_binds {u v : ℝ} (hf : (u,v) ∈ F h0 h1)
    (hmax : ∀ z ∈ F h0 h1, z.1 ≤ u) : Q l u v = 0 := by
  have hu : 0 < u := hf.1.1
  have hv : 0 < v := hf.1.2.2.1
  have hu1 := F_gt h0 h1 hmax hv
  have hp := F_binds h0 h1 hf hmax
  refine le_antisymm ((face h0 h1 hu hv).mp hf.2) ?_
  by_contra! hq
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ P l u t := by
    by_contra! h
    let w := fun s : ℝ => (1-s)*v+s*t
    have hc : Continuous (fun s => Q l u (w s)) := by unfold Q w; fun_prop
    have hw : Q l u (w 0) < 0 := by simpa [w] using hq
    have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), Q l u (w s) < 0 :=
      (hc.continuousWithinAt : ContinuousWithinAt _ (Ioi (0:ℝ)) 0).eventually (gt_mem_nhds hw)
    have hr : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
    have hl : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
    obtain ⟨s,hs,hs₀,hs₁⟩ := (hev.and (hr.and hl)).exists
    have hw' : 0 < w s := add_pos (mul_pos (sub_pos.mpr hs₁) hv) (mul_pos hs₀ ht)
    have he : P l u (w s) = (1-s)*P l u v+s*P l u t -
        (1-l+l*u)*l*(3*u+1)*s*(1-s)*(v-t)^2 := by unfold w P; ring
    have hw'' : P l u (w s) < 0 := by
      rw [he,hp,mul_zero,zero_add]
      have hm : 0 < 1-l+l*u := by linarith [mul_pos h0 hu]
      have := sub_pos.mpr hs₁
      exact sub_neg.mpr ((mul_neg_of_pos_of_neg hs₀ h).trans_le (by positivity))
    have hcp : Continuous (fun x => P l x (w s)) := by unfold P; fun_prop
    have hcq : Continuous (fun x => Q l x (w s)) := by unfold Q; fun_prop
    have hevp : ∀ᶠ x in 𝓝[>] u, P l x (w s) < 0 :=
      (hcp.continuousWithinAt : ContinuousWithinAt _ (Ioi u) u).eventually (gt_mem_nhds hw'')
    have hevq : ∀ᶠ x in 𝓝[>] u, Q l x (w s) < 0 :=
      (hcq.continuousWithinAt : ContinuousWithinAt _ (Ioi u) u).eventually (gt_mem_nhds hs)
    have hr' : ∀ᶠ x in 𝓝[>] u, u < x := self_mem_nhdsWithin
    obtain ⟨x,hx,hx',hux⟩ := (hevp.and (hevq.and hr')).exists
    exact hux.not_ge (hmax (x,w s) ⟨(domain h0 h1 (hu.trans hux) hw').mpr hx.le,
      (face h0 h1 (hu.trans hux) hw').mpr hx'.le⟩)
  obtain ⟨_,het⟩ := tangency hu hv hp.le hn (h1.trans (by norm_num)) h0
  have hv1 : 1 < v := by
    by_contra! h
    have hs : v^2 ≤ 1 := by nlinarith
    linarith only [het,hu1,mul_pos (sub_pos.mpr h1) (show 0 < 4*u+1 by positivity),
      mul_nonneg (show 0 ≤ l*(3*u+1) by positivity) (sub_nonneg.mpr hs)]
  have hm : 0 < (1-l+l*u)*(1-l+l*v) :=
    mul_pos (add_pos (by linarith) (by positivity)) (add_pos (by linarith) (by positivity))
  have he : v * Q l u v - 2*P l u v =
      (1-l+l*u)*(1-l+l*v)*((u+1)*v-2*u) := by unfold P Q; ring
  apply (edge_pos hu1 hv1 _ het).ne' hp
  by_contra! h
  linarith only [he,hp,mul_neg_of_pos_of_neg hv hq,mul_pos hm (sub_pos.mpr h)]

def coeff (l d : ℝ) := 10*l^2+31*l-3+7*l*(1+l)*d

theorem F_poly {u v : ℝ} (hf : (u,v) ∈ F h0 h1)
    (hmax : ∀ z ∈ F h0 h1, z.1 ≤ u) : 1 < u ∧ (u-1)*coeff l (u-1) = 6*(1-5*l) := by
  have hu : 0 < u := hf.1.1
  have hv : 0 < v := hf.1.2.2.1
  have hu1 := F_gt h0 h1 hmax hv
  have hp := F_binds h0 h1 hf hmax
  have hq := F_face_binds h0 h1 hf hmax
  have hm : 0 < (1-l+l*u)*(1-l+l*v) :=
    mul_pos (add_pos (by linarith) (by positivity)) (add_pos (by linarith) (by positivity))
  have he : v * Q l u v - 2*P l u v =
      (1-l+l*u)*(1-l+l*v)*((u+1)*v-2*u) := by unfold P Q; ring
  rw [hq,hp,mul_zero,mul_zero,sub_zero] at he
  have hv' : v = 2*u/(u+1) := by
    rw [eq_div_iff (by positivity)]
    linarith [(mul_eq_zero.mp he.symm).resolve_left hm.ne']
  have h : (u+1)*Q l u v = (u-1)*((u-1)*coeff l (u-1)-6*(1-5*l)) := by
    rw [hv']; unfold Q coeff; field_simp; ring
  rw [hq,mul_zero] at h
  exact ⟨hu1,sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (sub_pos.mpr hu1).ne')⟩

lemma log_linear {f : ℝ → ℝ} (h : Tendsto f (𝓝[<] (1/5:ℝ)) (𝓝 1))
    (hp : ∀ᶠ t in 𝓝[<] (1/5:ℝ), 1 < f t) :
    Tendsto (fun t => Real.log (f t)/(f t-1)) (𝓝[<] (1/5:ℝ)) (𝓝 1) := by
  have hi := h.inv₀ one_ne_zero
  rw [inv_one] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hi tendsto_const_nhds
  · filter_upwards [hp] with t ht
    have ht' := zero_lt_one.trans ht
    rw [le_div_iff₀ (sub_pos.mpr ht)]
    have he : (f t)⁻¹*(f t-1) = 1-(f t)⁻¹ := by field_simp
    rw [he]
    exact Real.one_sub_inv_le_log_of_pos ht'
  filter_upwards [hp] with t ht
  rw [div_le_iff₀ (sub_pos.mpr ht),one_mul]
  exact Real.log_le_sub_one_of_pos (zero_lt_one.trans ht)

theorem threshold_ratio (u : ℝ → ℝ)
    (hm : ∀ t : ℝ, ∀ h : 0 < t, ∀ h' : t < 1/5,
       ∃ v, (u t,v) ∈ F h h' ∧ ∀ z ∈ F h h', z.1 ≤ u t) :
    Tendsto (fun t => Real.log (u t)/Real.log ((1-t)/(4*t)))
      (𝓝[<] (1/5:ℝ)) (𝓝 (4/3)) := by
  let D := 𝓝[<] (1/5:ℝ)
  have ht : Tendsto (fun t : ℝ => t) D (𝓝 (1/5)) := nhdsWithin_le_nhds
  have hl : ∀ᶠ t in D, 1/6 < t := ht.eventually (lt_mem_nhds (by norm_num))
  have hh : ∀ᶠ t in D, t < 1/5 := self_mem_nhdsWithin
  have he : ∀ᶠ t in D, 1 < u t ∧ (u t-1)*coeff t (u t-1) = 6*(1-5*t) ∧
      1 ≤ coeff t (u t-1) := by
    filter_upwards [hl,hh] with t h h'
    have hp : 0 < t := by linarith
    obtain ⟨v,hf,hf'⟩ := hm t hp h'
    obtain ⟨hu,hu'⟩ := F_poly hp h' hf hf'
    refine ⟨hu,hu',?_⟩
    unfold coeff
    linarith [sq_nonneg t,mul_pos (show 0 < 7*t*(1+t) by positivity) (sub_pos.mpr hu)]
  have hu : Tendsto u D (𝓝 1) := by
    have hb : Tendsto (fun t => 1+6*(1-5*t)) D (𝓝 1) := by
      convert (tendsto_const_nhds (x := (1:ℝ))).add
        (((tendsto_const_nhds (x := (1:ℝ))).sub (ht.const_mul 5)).const_mul 6) using 2
      norm_num
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    · exact he.mono fun _ h => h.1.le
    filter_upwards [he] with t h
    linarith [mul_nonneg (sub_nonneg.mpr h.1.le) (sub_nonneg.mpr h.2.2)]
  let s := fun t : ℝ => (1-t)/(4*t)
  have hs : Tendsto s D (𝓝 1) := by
    convert ((tendsto_const_nhds (x := (1:ℝ))).sub ht).div (ht.const_mul 4) (by norm_num) using 2
    norm_num
  have hsp : ∀ᶠ t in D, 1 < s t := by
    filter_upwards [hl,hh] with t h h'
    exact (lt_div_iff₀ (by linarith : 0 < 4*t)).mpr (by linarith)
  have hc : Tendsto (fun t => coeff t (u t - 1)) D (𝓝 (coeff (1/5) (1-1))) := by
    unfold coeff
    exact ((((ht.pow 2).const_mul 10).add (ht.const_mul 31)).sub_const 3).add
      (((ht.const_mul 7).mul (ht.const_add 1)).mul (hu.sub_const 1))
  have hrat := (ht.const_mul 24).div hc (by norm_num [coeff])
  have hfin := ((log_linear hu (he.mono fun _ h => h.1)).div (log_linear hs hsp)
    one_ne_zero).mul hrat
  norm_num [coeff] at hfin
  refine hfin.congr' ?_
  filter_upwards [he,hsp,hl] with t h hsp' hl'
  have hs1 := (sub_pos.mpr hsp').ne'
  have hu1 := (sub_pos.mpr h.1).ne'
  have hlog := (Real.log_pos hsp').ne'
  have hco := (zero_lt_one.trans_le h.2.2).ne'
  have hf : 24*t*(s t-1) = (u t-1)*coeff t (u t-1) := by
    rw [h.2.1]
    have hp : 0 < t := by linarith
    unfold s; field_simp; ring
  change Real.log (u t)/(u t-1)/(Real.log (s t)/(s t-1))*(24*t/coeff t (u t-1)) =
    Real.log (u t)/Real.log (s t)
  field_simp
  linear_combination Real.log (u t)*hf

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Edge
