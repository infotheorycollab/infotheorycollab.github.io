module
public import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Regime D. The rightmost point above a fixed ordinate admits a supporting
line with nonnegative slope. Comparing secants across the cut gives the
multiplier directly, avoiding unbounded infima of real affine functions. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents

open Set Real

def supportCost (K : Set (ℝ × ℝ)) (c h : ℝ) : ℝ :=
  h*c + sSup ((fun z : ℝ × ℝ => z.1 - h*z.2) '' K)

section
variable {K : Set (ℝ × ℝ)} {a c : ℝ}

private theorem compare_secants (hK : Convex ℝ K)
    (ha : ∀ z ∈ K, z.2 = c → z.1 ≤ a)
    {u v : ℝ × ℝ} (hu : u ∈ K) (hv : v ∈ K) (huc : u.2 < c) (hvc : c < v.2) :
    (v.1-a)/(v.2-c) ≤ (a-u.1)/(c-u.2) := by
  have hd : 0 < v.2-u.2 := sub_pos.mpr (huc.trans hvc)
  have hp := sub_pos.mpr huc
  have hq := sub_pos.mpr hvc
  have hz := hK hu hv (div_nonneg hq.le hd.le) (div_nonneg hp.le hd.le)
    (by field_simp; ring)
  have hz2 : (((v.2-c)/(v.2-u.2)) • u + ((c-u.2)/(v.2-u.2)) • v).2 = c := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring
  have hl := ha _ hz hz2
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hl
  field_simp at hl ⊢
  linarith

theorem support_cut (hK : Convex ℝ K) (hcpt : IsCompact K)
    (ho : (0,0) ∈ K) (hc : 0 < c) (hp : (a,c) ∈ K)
    (ha : ∀ z ∈ K, z.2 = c → z.1 ≤ a)
    {m : ℝ × ℝ} (hm : m ∈ K) (hd : c < m.2) (hmx : a ≤ m.1) :
    sInf (supportCost K c '' Ici 0) = a ∧
    IsGreatest (Prod.fst '' {z ∈ K | z.2 ≤ c}) a ∧
    ∃ h ≥ 0, supportCost K c h = a := by
  let slopes := {r : ℝ | ∃ v ∈ K, c < v.2 ∧ r = (v.1-a)/(v.2-c)}
  have hmem : (m.1-a)/(m.2-c) ∈ slopes := ⟨m,hm,hd,rfl⟩
  have hub (u : ℝ × ℝ) (hu : u ∈ K) (huc : u.2 < c) :
      (a-u.1)/(c-u.2) ∈ upperBounds slopes := by
    rintro r ⟨v,hv,hvc,rfl⟩
    exact compare_secants hK ha hu hv huc hvc
  have hb : BddAbove slopes := ⟨_,hub _ ho hc⟩
  let h := sSup slopes
  have hh : 0 ≤ h := le_trans (div_nonneg (sub_nonneg.mpr hmx) (sub_nonneg.mpr hd.le))
    (le_csSup hb hmem)
  have hline (z : ℝ × ℝ) (hz : z ∈ K) : z.1-h*z.2 ≤ a-h*c := by
    rcases lt_trichotomy z.2 c with l|e|g
    · have hh' : h ≤ (a-z.1)/(c-z.2) :=
        csSup_le ⟨_,hmem⟩ (hub z hz l)
      linarith [(le_div_iff₀ (sub_pos.mpr l)).mp hh']
    · rw [e]
      linarith [ha z hz e]
    · have hh' : (z.1-a)/(z.2-c) ≤ h := le_csSup hb ⟨z,hz,g,rfl⟩
      linarith [(div_le_iff₀ (sub_pos.mpr g)).mp hh']
  have lower (t : ℝ) : a ≤ supportCost K c t := by
    have hb' := hcpt.bddAbove_image (f := fun z : ℝ × ℝ => z.1-t*z.2)
      (continuous_fst.sub (continuous_const.mul continuous_snd)).continuousOn
    have hw := le_csSup hb' (mem_image_of_mem _ hp)
    change a-t*c ≤ _ at hw
    unfold supportCost
    linarith
  have he : supportCost K c h = a := by
    refine le_antisymm ?_ (lower h)
    unfold supportCost
    rw [add_comm, ← le_sub_iff_add_le]
    refine csSup_le ⟨_,mem_image_of_mem _ hp⟩ ?_
    rintro _ ⟨z,hz,rfl⟩
    exact hline z hz
  refine ⟨?_, ⟨⟨(a,c),⟨hp,le_rfl⟩,rfl⟩,?_⟩,h,hh,he⟩
  · have hg : IsLeast (supportCost K c '' Ici 0) a := by
      refine ⟨⟨h,hh,he⟩,?_⟩
      rintro _ ⟨t,_,rfl⟩
      exact lower t
    exact hg.csInf_eq
  · rintro _ ⟨z,⟨hz,hzc⟩,rfl⟩
    linarith [hline z hz,mul_le_mul_of_nonneg_left hzc hh]

end

def logGamma (A1 A2 : ArrivalLaw) (ch : TwoUserMprChannel) (p1 p2 : ℝ) : Set (ℝ × ℝ) :=
  {z | (exp z.1,exp z.2) ∈ GammaBar A1 A2 ch p1 p2}

/-- Variational evaluation at an interior ordinate below the rightmost
point. Geometry of the logarithmic domain is explicit in the hypotheses. -/
theorem thm1_regimeD_support {A1 A2 : ArrivalLaw} {ch : TwoUserMprChannel}
    {p1 p2 x y X Y : ℝ}
    (hconv : Convex ℝ (logGamma A1 A2 ch p1 p2))
    (hcpt : IsCompact (logGamma A1 A2 ch p1 p2))
    (hp : (x,y) ∈ GammaBar A1 A2 ch p1 p2)
    (hslice : ∀ t, (t,y) ∈ GammaBar A1 A2 ch p1 p2 → t ≤ x)
    (hm : (X,Y) ∈ GammaBar A1 A2 ch p1 p2)
    (hx : x ≤ X) (hy : 1 < y) (hY : y < Y) :
    let K := logGamma A1 A2 ch p1 p2
    sInf (supportCost K (log y) '' Ici 0) = log x ∧
    IsGreatest (Prod.fst '' {z ∈ K | z.2 ≤ log y}) (log x) ∧
    ∃ h ≥ 0, supportCost K (log y) h = log x := by
  intro K
  have hx0 : 0 < x := hp.1
  have hX0 : 0 < X := hm.1
  have hy0 : 0 < y := hp.2.2.1
  have hY0 : 0 < Y := hm.2.2.1
  refine support_cut (m := (log X, log Y)) hconv hcpt ?_ (log_pos hy) ?_ ?_ ?_
    (log_lt_log hy0 hY) (log_le_log hx0 hx)
  · change (exp 0,exp 0) ∈ GammaBar A1 A2 ch p1 p2
    rw [exp_zero]
    exact ⟨one_pos,A1.one_lt_radius,one_pos,A2.one_lt_radius,by
      simp [phi12,phi12Gen,ArrivalLaw.mgf_one]⟩
  · change (exp (log x),exp (log y)) ∈ GammaBar A1 A2 ch p1 p2
    rwa [exp_log hx0,exp_log hy0]
  · intro z hz he
    change (exp z.1,exp z.2) ∈ GammaBar A1 A2 ch p1 p2 at hz
    rw [he,exp_log hy0] at hz
    exact (le_log_iff_exp_le hx0).mpr (hslice _ hz)
  · change (exp (log X),exp (log Y)) ∈ GammaBar A1 A2 ch p1 p2
    rwa [exp_log hX0,exp_log hY0]


/-- The replacement for Regime B's open-quadrant assertion follows directly
from the face difference equation, with no compactness hypotheses. -/
theorem face1_crossing_location {A1 A2 : ArrivalLaw} {ch : TwoUserMprChannel}
    {p1 p2 x y : ℝ} (hp1 : p1 ∈ Ioc (0:ℝ) 1) (hp2 : p2 ∈ Ioc (0:ℝ) 1)
    (hmu2 : 0 < ch.mu2 p1 p2) (hx : 1 < x)
    (hm : (x,y) ∈ GammaBar A1 A2 ch p1 p2)
    (he : phi1 A1 A2 ch p1 x y = phi12 A1 A2 ch p1 p2 x y) :
    1 ≤ y ∧ (y = 1 ↔ ch.nu1 p1 = ch.mu1 p1 p2) := by
  have hx0 : 0 < x := hm.1
  have hy0 : 0 < y := hm.2.2.1
  have ha : 0 < 1-x⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hx)
  have hq := ch.mu12_le_mu2 hp1.1.le hp1.2 hp2.1.le
  have hk : 0 < ch.mu2 p1 p2 - ch.mu12 p1 p2*(1-x⁻¹) := by
    linarith [mul_le_mul_of_nonneg_right hq ha.le, mul_pos hmu2 (inv_pos.mpr hx0)]
  have hf : (ch.mu2 p1 p2 - ch.mu12 p1 p2*(1-x⁻¹))*(1-y⁻¹) =
      (ch.nu1 p1 - ch.mu1 p1 p2)*(1-x⁻¹) := by
    apply mul_left_cancel₀ (mul_pos (A1.mgf_pos hx0 hm.2.1)
      (A2.mgf_pos hy0 hm.2.2.2.1)).ne'
    unfold phi1 phi12 phi1Gen phi12Gen at he
    linarith only [he]
  constructor
  · have hpos := mul_nonneg (sub_nonneg.mpr (ch.mu1_le_nu1 hp1.1.le hp2.1.le)) ha.le
    by_contra! hy
    have hneg := mul_neg_of_pos_of_neg hk
      (sub_neg.mpr (one_lt_inv₀ hy0 |>.mpr hy))
    linarith only [hf,hpos,hneg]
  constructor
  · intro hy
    rw [hy,inv_one,sub_self,mul_zero] at hf
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf.symm).resolve_right ha.ne')
  · intro hq'
    rw [hq',sub_self,zero_mul] at hf
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left hk.ne')
    exact inv_eq_one.mp heq.symm

section
open Filter Topology

/-- Geometry at the rightmost point of an intersection. Vertical descent
at U enters the interior of the face constraint J. Therefore a lower
point of K in the positive orthant has strictly smaller abscissa. -/
theorem strict_cut {K J : Set (ℝ × ℝ)} {U M P : ℝ × ℝ}
    (hK : Convex ℝ K) (ho : (0,0) ∈ K)
    (hU : U ∈ K ∩ J) (hUmax : ∀ z ∈ K ∩ J, z.1 ≤ U.1)
    (hM : M ∈ K) (hMmax : ∀ z ∈ K, z.1 ≤ M.1)
    (huniq : ∀ z ∈ K, z.1 = M.1 → z.2 = M.2)
    (hdown : ∀ y : ℝ, 0 ≤ y → y < U.2 → (U.1,y) ∈ interior J)
    (hp : P ∈ K) (hp0 : 0 ≤ P.2) (hpU : P.2 < U.2) (hpM : P.2 < M.2)
    (hu : 0 < U.1) : P.1 < U.1 ∧ U.1 ≤ M.1 := by
  have hum := hMmax U hU.1
  refine ⟨?_,hum⟩
  by_contra! hg
  have hlt : U.1 < M.1 := by
    refine lt_of_le_of_ne hum ?_
    intro e
    exact hpM.ne (huniq _ hp (le_antisymm (hMmax _ hp) (e.symm.le.trans hg)))
  have hp1 := hu.trans_le hg
  let r := U.1/P.1
  have hr : 0 ≤ r := div_nonneg hu.le hp1.le
  have hr1 : r ≤ 1 := (div_le_one hp1).mpr hg
  let q : ℝ × ℝ := (U.1, r*P.2)
  have hq : q ∈ K := by
    have h := hK hp ho hr (sub_nonneg.mpr hr1) (by ring)
    have e : r • P + (1-r) • ((0,0):ℝ × ℝ) = q := by
      ext <;> simp [q, r, div_mul_cancel₀ _ hp1.ne']
    rwa [e] at h
  have hj : q ∈ interior J := hdown _ (mul_nonneg hr hp0)
    ((mul_le_of_le_one_left hp0 hr1).trans_lt hpU)
  let z : ℝ → ℝ × ℝ := fun t => (1-t) • q + t • M
  have hz : Continuous z := (continuous_const.sub continuous_id).smul continuous_const |>.add
    (continuous_id.smul continuous_const)
  have hz0 : z 0 = q := by simp [z]
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), z t ∈ J := by
    apply (hz.continuousWithinAt : ContinuousWithinAt z (Ioi 0) 0).eventually
    rw [hz0]
    exact mem_interior_iff_mem_nhds.mp hj
  have hright : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hleft : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨t,ht,hp',ht'⟩ := (he.and (hright.and hleft)).exists
  change 0 < t at hp'
  change t < 1 at ht'
  have hle := hUmax (z t) ⟨hK hq hM (sub_nonneg.mpr ht'.le) hp'.le (by ring),ht⟩
  change (1-t)*U.1 + t*M.1 ≤ U.1 at hle
  linarith [mul_pos hp' (sub_pos.mpr hlt)]

end


open Filter Topology

theorem ArrivalLaw.mgf_continuousAt (A : ArrivalLaw) {x : ℝ} (hx : 0 < x)
    (hR : (x : WithTop ℝ) < A.radius) : ContinuousAt A.mgf x := by
  obtain ⟨r,hxr,hr⟩ : ∃ r : ℝ, x < r ∧ (r : WithTop ℝ) < A.radius := by
    generalize A.radius = R at *
    cases R with
    | top => exact ⟨x+1, by linarith, WithTop.coe_lt_top _⟩
    | coe y =>
      obtain ⟨r,h1,h2⟩ := exists_between (WithTop.coe_lt_coe.mp hR)
      exact ⟨r,h1,WithTop.coe_lt_coe.mpr h2⟩
  have h : ContinuousOn A.mgf (Ioo 0 r) := by
    refine continuousOn_tsum (f := fun k : ℕ => fun z : ℝ => A.pmf k * z^k)
      (fun k => (continuous_const.mul (continuous_id.pow k)).continuousOn)
      (A.summable_mgf r (hx.trans hxr).le hr) ?_
    intro n z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (A.pmf_nonneg _) (pow_nonneg hz.1.le _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1.le hz.2.le _) (A.pmf_nonneg _)
  exact h.continuousAt (Ioo_mem_nhds hx hxr)

/-- In logarithmic coordinates the first face strictly relaxes vertically
below any feasible point. Radius constraints are imposed by logGamma. -/
theorem face1_relaxes {A1 A2 : ArrivalLaw} {ch : TwoUserMprChannel} {p x y : ℝ}
    (hp : p ∈ Ioc (0:ℝ) 1) (hm : (x,y) ∈ GammaBar1 A1 A2 ch p)
    (hx1 : 1 < x) {t : ℝ} (ht : t < log y) :
    (log x,t) ∈ interior {z : ℝ × ℝ | phi1 A1 A2 ch p (exp z.1) (exp z.2) ≤ 1} := by
  have hx : 0 < x := hm.1
  have hy : 0 < y := hm.2.2.1
  have hty := (lt_log_iff_exp_lt hy).mp ht
  have hrt := (WithTop.coe_lt_coe.mpr hty).trans hm.2.2.2.1
  have he : phi1 A1 A2 ch p x (exp t) < 1 := by
    have hnu : ch.nu1 p ≤ 1 :=
      (mul_le_mul_of_nonneg_left ch.q1_1_le_one hp.1.le).trans (by simpa using hp.2)
    have hfac : 0 < 1-ch.nu1 p*(1-x⁻¹) := by
      linarith [mul_le_mul_of_nonneg_right hnu (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx1.le)),
        inv_pos.mpr hx]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (A2.mgf_strictMono (exp_pos t) hty hm.2.2.2.1)
        (A1.mgf_pos hx hm.2.1)) hfac) hm.2.2.2.2
  let u := (log x,t)
  have h1 : ContinuousAt (fun z : ℝ × ℝ => exp z.1) u := continuous_fst.rexp.continuousAt
  have h2 : ContinuousAt (fun z : ℝ × ℝ => exp z.2) u := continuous_snd.rexp.continuousAt
  have hm1 : ContinuousAt A1.mgf (exp u.1) := by
    change ContinuousAt A1.mgf (exp (log x))
    rw [exp_log hx]
    exact A1.mgf_continuousAt hx hm.2.1
  have hm2 : ContinuousAt A2.mgf (exp u.2) := A2.mgf_continuousAt (exp_pos t) hrt
  have h1c := hm1.comp' (f := fun z : ℝ × ℝ => exp z.1) (x := u) h1
  have h2c := hm2.comp' (f := fun z : ℝ × ℝ => exp z.2) (x := u) h2
  have c1 : ContinuousAt (fun _ : ℝ × ℝ => (1 : ℝ)) u := continuousAt_const
  have cn : ContinuousAt (fun _ : ℝ × ℝ => ch.nu1 p) u := continuousAt_const
  have hφ : ContinuousAt (fun z : ℝ × ℝ => phi1 A1 A2 ch p (exp z.1) (exp z.2)) u :=
    (h1c.mul h2c).mul (c1.sub (cn.mul (c1.sub (h1.inv₀ (exp_pos _).ne'))))
  apply mem_interior_iff_mem_nhds.mpr
  have hs : phi1 A1 A2 ch p (exp u.1) (exp u.2) < 1 := by
    simpa only [u,exp_log hx] using he
  exact (hφ.eventually (gt_mem_nhds hs)).mono fun _ h => h.le

/-- Strict Regime D comparison for the actual constrained optimizers.
The logarithmic domain is assumed convex with unique rightmost point. -/
theorem thm1_regimeD_strict {A1 A2 : ArrivalLaw} {ch : TwoUserMprChannel}
    {p1 p2 x y X Y u v : ℝ} (hp1 : p1 ∈ Ioc (0:ℝ) 1)
    (hconv : Convex ℝ (logGamma A1 A2 ch p1 p2))
    (hm : (X,Y) ∈ GammaBar A1 A2 ch p1 p2)
    (hmax : ∀ z ∈ GammaBar A1 A2 ch p1 p2, z.1 ≤ X)
    (huniq : ∀ z ∈ GammaBar A1 A2 ch p1 p2, z.1 = X → z.2 = Y)
    (hf : (u,v) ∈ GammaBar A1 A2 ch p1 p2 ∩ GammaBar1 A1 A2 ch p1)
    (hfmax : ∀ z ∈ GammaBar A1 A2 ch p1 p2 ∩ GammaBar1 A1 A2 ch p1, z.1 ≤ u)
    (hpt : (x,y) ∈ GammaBar A1 A2 ch p1 p2)
    (hu : 1 < u) (hy : 1 < y) (hyv : y < v) (hyY : y < Y) :
    log x < log u ∧ log u ≤ log X := by
  let J := {z : ℝ × ℝ | phi1 A1 A2 ch p1 (exp z.1) (exp z.2) ≤ 1}
  have hx0 : 0 < x := hpt.1
  have hX0 : 0 < X := hm.1
  have hy0 : 0 < y := hpt.2.2.1
  have hY0 : 0 < Y := hm.2.2.1
  have hu0 : 0 < u := hf.1.1
  have hv0 : 0 < v := hf.1.2.2.1
  refine strict_cut (J := J) (M := (log X,log Y)) (P := (log x,log y)) (U := (log u,log v))
    hconv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (log_pos hy).le (log_lt_log hy0 hyv)
    (log_lt_log hy0 hyY) (log_pos hu)
  · change (exp 0,exp 0) ∈ GammaBar A1 A2 ch p1 p2
    rw [exp_zero]
    exact ⟨one_pos,A1.one_lt_radius,one_pos,A2.one_lt_radius,by
      simp [phi12,phi12Gen,ArrivalLaw.mgf_one]⟩
  · constructor
    · change (exp (log u),exp (log v)) ∈ GammaBar A1 A2 ch p1 p2
      rw [exp_log hu0,exp_log hv0]
      exact hf.1
    · change phi1 A1 A2 ch p1 (exp (log u)) (exp (log v)) ≤ 1
      rw [exp_log hu0,exp_log hv0]
      exact hf.2.2.2.2.2
  · rintro z ⟨hz,hj⟩
    exact (le_log_iff_exp_le hu0).mpr (hfmax (exp z.1,exp z.2)
      ⟨hz,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hj⟩)
  · change (exp (log X),exp (log Y)) ∈ GammaBar A1 A2 ch p1 p2
    rwa [exp_log hX0,exp_log hY0]
  · exact fun z hz => (le_log_iff_exp_le hX0).mpr (hmax (exp z.1,exp z.2) hz)
  · intro z hz e
    have he := huniq (exp z.1,exp z.2) hz (by change exp z.1 = X; rw [e]; exact exp_log hX0)
    exact exp_injective (by rw [exp_log hY0]; exact he)
  · exact fun _ _ ht => face1_relaxes hp1 hf.2 hu ht
  · change (exp (log x),exp (log y)) ∈ GammaBar A1 A2 ch p1 p2
    rwa [exp_log hx0,exp_log hy0]

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents
