import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.Feasible

namespace InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
open Filter Topology Set
noncomputable section

lemma tanh_k {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) : Real.tanh (kappa q) = 1-2*q := by
  have hp : 0 < 1-q := by linarith
  rw [Real.tanh_eq_sinh_div_cosh, div_eq_iff (Real.cosh_pos _).ne',
    Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have he : Real.exp (kappa q)^2 = (1-q)/q := by
    rw [exp_kappa hq (by linarith),Real.sq_sqrt (by positivity)]
  have hg := (eq_div_iff hq.ne').mp he
  field_simp
  linarith

lemma c_hyperbolic {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    C_bsc q = (kappa q * Real.tanh (kappa q) - logCosh (kappa q)) / Real.log 2 := by
  rw [C_bsc, ← RParam_one hq hq', RParam_eq_tanh hq hq' one_pos, div_one]

lemma v_hyperbolic {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    V_bsc q = (kappa q)^2 * ((Real.cosh (kappa q))^2)⁻¹ / Real.log 2 := by
  have h := two_sqrt_pq_mul_cosh_kappa hq (by linarith)
  have h1 : (Real.cosh (kappa q))⁻¹ = 2*Real.sqrt ((1-q)*q) :=
    (eq_inv_of_mul_eq_one_left h).symm
  rw [V_bsc,L_bsc_eq_two_kappa,← inv_pow,h1,mul_pow,mul_pow,Real.sq_sqrt
    (mul_nonneg (by linarith) hq.le)]
  ring

lemma eprime_zero {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    E0_deriv q 0 = C_bsc q := by
  rw [E0_deriv_eq_RParam hq (by linarith) (by norm_num),add_zero,RParam_one hq hq']; rfl

lemma eprime_deriv {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    HasDerivAt (E0_deriv q) (-V_bsc q) 0 := by
  let z := fun u : ℝ => kappa q / (1+u)
  have hz : HasDerivAt z (-kappa q) 0 := by
    simpa using! ((hasDerivAt_const (0 : ℝ) (kappa q)).div ((hasDerivAt_id' (0 : ℝ)).const_add 1) (by norm_num))
  have hd := ((hz.fun_mul ((hasDerivAt_tanh (z 0)).comp 0 hz)).fun_sub
    ((hasDerivAt_logCosh (z 0)).comp 0 hz)).div_const (Real.log 2)
  refine HasDerivAt.congr_of_eventuallyEq (f := fun u => (z u * Real.tanh (z u) -
    logCosh (z u)) / Real.log 2) ?_ ?_
  · rw [v_hyperbolic hq hq']
    convert hd using 1 <;> try rfl
    simp only [Function.comp_apply,z,add_zero,div_one]
    ring
  · filter_upwards [lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with u hu
    rw [E0_deriv_eq_RParam hq (by linarith) hu,RParam_eq_tanh hq hq' (by linarith)]

lemma first_order {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) :
    Tendsto (fun x : ℝ => (f x - f 0)/x) (𝓝[>] 0) (𝓝 d) := by
  simpa only [zero_add, smul_eq_mul,div_eq_inv_mul] using hf.tendsto_slope_zero_right

lemma e_zero_asymptotics {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    Tendsto (fun x => E0_bsc q x / x) (𝓝[>] 0) (𝓝 (C_bsc q)) ∧
    Tendsto (fun x => (C_bsc q - E0_bsc q x / x)/x) (𝓝[>] 0) (𝓝 (V_bsc q/2)) := by
  have h0 := E0_bsc_zero hq (by linarith)
  have h1 := eprime_zero hq hq'
  have hd := hasDerivAt_E0_bsc hq hq' (by norm_num : (-1 : ℝ)<0)
  refine ⟨by simpa [h0,h1] using first_order hd, ?_⟩
  have hp : Tendsto (fun x => (C_bsc q - E0_deriv q x) / (2*x)) (𝓝[>] 0)
      (𝓝 (V_bsc q/2)) := by
    have hh := ((first_order (eprime_deriv hq hq')).neg).div_const 2
    rw [neg_neg] at hh
    convert hh using 1
    ext x
    rw [h1]; ring
  have hh : Tendsto (fun x => (C_bsc q*x - E0_bsc q x) / x^2) (𝓝[>] 0)
      (𝓝 (V_bsc q/2)) := by
    apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun x => C_bsc q - E0_deriv q x)
      (g' := fun x => 2*x) _ _ _ _ _ hp
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 0 < x at hx
      simpa using! (((hasDerivAt_id' x).const_mul (C_bsc q)).fun_sub
        (hasDerivAt_E0_bsc hq hq' (show -1 < x by linarith)))
    · exact Eventually.of_forall fun x => by simpa using! (hasDerivAt_id' x).pow 2
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (mul_pos (by norm_num : (0 : ℝ) < 2) (show 0 < x from hx)).ne'
    · have hl := ((continuousAt_const (y := C_bsc q)).mul (continuousAt_id (x := (0 : ℝ)))).sub hd.continuousAt
      simpa [h0] using! hl.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · simpa using! ((continuousAt_id (x := (0 : ℝ))).pow 2).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  field_simp

def energy (q x : ℝ) := (logCosh (kappa q) - logCosh ((1-2*x)*kappa q)) / Real.log 2

lemma energy_eq {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) (x : ℝ) :
    energy q x = -log2 (A_cut q x) := by
  rw [A_cut_eq_cosh hq (by linarith) x,L_bsc_eq_two_kappa]
  rw [show (x-1/2)*(2*kappa q) = -((1-2*x)*kappa q) by ring,Real.cosh_neg]
  have hh : 2 * Real.sqrt ((1-q)*q) = (Real.cosh (kappa q))⁻¹ :=
    eq_inv_of_mul_eq_one_left (two_sqrt_pq_mul_cosh_kappa hq (by linarith))
  rw [hh,log2_mul (inv_ne_zero (Real.cosh_pos _).ne') (Real.cosh_pos _).ne',log2_inv]
  unfold energy log2 logCosh
  ring

lemma energy_deriv {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    HasDerivAt (energy q) (C1_bsc q) 0 := by
  have h := ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub 1).mul_const (kappa q))
  have he := (((hasDerivAt_logCosh _).comp 0 h).const_sub
    (logCosh (kappa q))).div_const (Real.log 2)
  convert he using 1 <;> try rfl
  simp only [mul_zero,sub_zero,one_mul,tanh_k hq hq',C1_bsc,ell_bsc_eq,L_bsc_eq_two_kappa]
  ring

def lamAt (q x : ℝ) := lambda2_bsc q (E0_bsc q x)

lemma high_domain {q x : ℝ} (hq : 0 < q) (hq' : q < 1/2) (hx : 0 < x) (hx3 : x ≤ 3) :
    0 < E0_bsc q x ∧ E0_bsc q x < F3_bsc q ∧ 0 < lamAt q x ∧ lamAt q x < x ∧
    energy q (lamAt q x) = E0_bsc q x ∧ rho0_bsc q (E0_bsc q x) = x := by
  have hm := E0_bsc_strictMono hq hq'
  have hp := (E0_bsc_zero hq (by linarith)).symm.trans_lt (hm (le_refl (0:ℝ)) hx.le hx)
  obtain ⟨hs,he⟩ := rhoStar_spec hq hq'
  have hF := (hm hx.le hs.le (by linarith [(rhoStar_gt_max hq hq').1] : x < rhoStar_bsc q)).trans_eq he
  have hD := E0_bsc_lt_D_bsc hq hq' hx.le
  obtain ⟨hl,ha⟩ := lambda2_spec hq hq' hp hD
  obtain ⟨hr,hr'⟩ := rho0_spec hq hq' hp hD
  refine ⟨hp,hF,hl.1,?_,?_,hm.injOn hr.le hx.le hr'⟩
  · have hab := (gallager_tilt_strict_lt hq hq' hx hx3).1
    rw [(gallager_tilt_strict_lt hq hq' hx hx3).2.1,← ha] at hab
    by_contra! hge
    have hle : x/(1+x) ≤ lambda2_bsc q (E0_bsc q x) :=
      le_trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith : x ≤ x*(1+x))) hge
    exact hab.not_ge ((A_cut_strictAntiOn_left hq hq').antitoneOn
      ⟨by positivity, hle.trans hl.2.le⟩ ⟨hl.1.le,hl.2.le⟩ hle)
  · rw [energy_eq hq hq',lamAt,ha,log2_two_rpow,neg_neg]

lemma lam_asymptotics {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    Tendsto (lamAt q) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x => lamAt q x / x) (𝓝[>] 0) (𝓝 (C_bsc q/C1_bsc q)) := by
  have hx : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x ≤ 3 :=
    (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 3)))
  have hy := hx.mono fun x h => (high_domain hq hq' h.1 h.2).2.2
  have hz : Tendsto (lamAt q) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds nhdsWithin_le_nhds
      (hy.mono fun _ h => h.1.le) (hy.mono fun _ h => h.2.1.le)
  have hz' : Tendsto (lamAt q) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz,hy.mono fun _ h => h.1⟩
  have h0 : energy q 0 = 0 := by simp [energy]
  have hl := (first_order (energy_deriv hq hq')).comp hz'
  refine ⟨hz, ((e_zero_asymptotics hq hq').1.div hl (C1_bsc_pos hq hq').ne').congr' ?_⟩
  filter_upwards [hx] with x h
  obtain ⟨hp,_,hpos,_,he,_⟩ := high_domain hq hq' h.1 h.2
  simp only [Pi.div_apply,Function.comp_apply,he,h0,sub_zero]
  field_simp

def focusCandidate (q x : ℝ) :=
  (1-2*lamAt q x)/(1-lamAt q x+(lamAt q x)^2) * (E0_bsc q x / x)

def loss (q : ℝ) := V_bsc q / 2 + (C_bsc q / C1_bsc q)*C_bsc q

lemma loss_pos {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) : 0 < loss q :=
  add_pos (half_pos (V_bsc_pos hq hq')) (mul_pos
    (div_pos (C_bsc_pos hq hq') (C1_bsc_pos hq hq')) (C_bsc_pos hq hq'))

lemma candidate_asymptotic {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    Tendsto (fun x => (C_bsc q - focusCandidate q x)/x) (𝓝[>] 0) (𝓝 (loss q)) := by
  obtain ⟨h1,h2⟩ := e_zero_asymptotics hq hq'
  obtain ⟨hl,hc⟩ := lam_asymptotics hq hq'
  have hd : Tendsto (fun x => (1+lamAt q x)/(1-lamAt q x+(lamAt q x)^2))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using! (hl.const_add 1).div ((hl.const_sub 1).add (hl.pow 2)) (by norm_num)
  have h := h2.add ((hc.mul hd).mul h1)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : 0 < 1-lamAt q x+(lamAt q x)^2 := by nlinarith [sq_nonneg (lamAt q x-1/2)]
  change 0 < x at hx
  unfold focusCandidate
  field_simp; ring

lemma focus_upper {q x R : ℝ} (hq : 0 < q) (hq' : q < 1/2)
    (hx : 0 < x) (hR : 0 < R) (hRC : R < C_bsc q)
    (he : E0_bsc q x < R*x) : anytimeReliability q R ≤ E0_bsc q x := by
  obtain ⟨hh,hmin,_⟩ := combined_converse hq hq' hR hRC
  rw [hmin] at hh
  refine (hh.trans (min_le_right _ _)).trans ?_
  let r := RParam q (1+x)
  have hr : 0 < r := RParam_pos hq hq' (by linarith)
  have hrR : r < R := by
    have htan := B_func_le_tangent hq hq' (by linarith : 1 ≤ 1+x) (le_refl 1)
    rw [B_func_one, ← E0_bsc_eq_B_func hq (by linarith) (by linarith)] at htan
    unfold r
    apply lt_of_mul_lt_mul_right _ hx.le
    linarith
  have hsp : E_sp q r = E0_bsc q x - x*r := by
    rw [E_sp_eq_spherePackingExp hq hq' hr (hrR.trans hRC), E0_bsc_eq_B_func hq
      (by linarith) (by linarith)]
    unfold r
    rw [spherePackingExp_RParam hq hq' (by linarith),add_sub_cancel_left]
  refine le_trans (b := R/(R-r)*E_sp q r) (csInf_le ⟨0,?_⟩ ⟨r,hr.le,hrR,rfl⟩) ?_
  · rintro _ ⟨u,hu,huR,rfl⟩
    refine mul_nonneg (div_nonneg hR.le (sub_nonneg.mpr huR.le)) ?_
    have h0 := E0_bsc_zero hq (by linarith)
    refine le_csSup ⟨D_bsc q,?_⟩ ⟨0,le_rfl,by simp [h0]⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (sub_le_self _ (mul_nonneg hz hu)).trans (E0_bsc_lt_D_bsc hq hq' hz).le
  · rw [hsp,div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hrR)]
    linarith [mul_lt_mul_of_pos_left he hr]

def slopeAt (q R : ℝ) := anytimeReliability q R / (C_bsc q - R)

lemma parametric_slope {q s : ℝ} (hq : 0 < q) (hq' : q < 1/2) (hs : 0 < s) :
    let x := fun R => s * (C_bsc q - R)
    Tendsto (fun R => E0_bsc q (x R)/(C_bsc q-R)) (𝓝[<] (C_bsc q)) (𝓝 (C_bsc q*s)) ∧
    (s * loss q < 1 → ∀ᶠ R in 𝓝[<] (C_bsc q), E0_bsc q (x R)/(C_bsc q-R) ≤ slopeAt q R) ∧
    (1 < s * (V_bsc q/2) → ∀ᶠ R in 𝓝[<] (C_bsc q), slopeAt q R ≤ E0_bsc q (x R)/(C_bsc q-R)) := by
  intro x
  have hx : Tendsto x (𝓝[<] (C_bsc q)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [x] using! (((continuousAt_id (x := C_bsc q)).tendsto.const_sub
        (C_bsc q)).const_mul s).mono_left (nhdsWithin_le_nhds (s := Iio (C_bsc q)))
    · filter_upwards [self_mem_nhdsWithin] with R hR
      exact mul_pos hs (sub_pos.mpr hR)
  have hd : ∀ᶠ R in 𝓝[<] (C_bsc q), 0 < R ∧ R < C_bsc q ∧ 0 < x R ∧ x R ≤ 3 :=
    (show ∀ᶠ R in 𝓝[<] (C_bsc q), 0 < R from mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (C_bsc_pos hq hq'))).and
      ((show ∀ᶠ R in 𝓝[<] (C_bsc q), R < C_bsc q from self_mem_nhdsWithin).and
      (hx.eventually ((show ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v from self_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 3))))))
  obtain ⟨h1,h2⟩ := e_zero_asymptotics hq hq'
  refine ⟨((h1.comp hx).mul_const s).congr' ?_, ?_, ?_⟩
  · filter_upwards [hd] with R h
    have hp := sub_pos.mpr h.2.1
    simp only [Function.comp_apply,x]
    field_simp
  · intro h
    filter_upwards [hd, ((candidate_asymptotic hq hq').comp hx).eventually
      (gt_mem_nhds ((lt_div_iff₀' hs).mpr h))] with R hR hh
    obtain ⟨hp,hRC,hx0,hx3⟩ := hR
    have hr : R < focusCandidate q (x R) := by
      have he := (div_lt_div_iff₀ hx0 hs).mp hh
      unfold x at he ⊢
      nlinarith
    obtain ⟨he,hf,_,_,_,hrho⟩ := high_domain hq hq' hx0 hx3
    have h3 := (E0_bsc_strictMono hq hq').monotoneOn hx0.le (by norm_num : (0 : ℝ) ≤ 3) hx3
    have hu := focusing_ratio hq hq' he h3
    rw [C_focus,hrho] at hu
    exact div_le_div_of_nonneg_right (le_csSup (anytimeReliability_bddAbove hq hq' hp)
      ⟨he,hr.trans_le (hu.trans (stack_code hq hq' he hf).2.2)⟩) (sub_nonneg.mpr hRC.le)
  · intro h
    filter_upwards [hd, (h2.comp hx).eventually (lt_mem_nhds ((div_lt_iff₀' hs).mpr h))]
      with R hR hh
    obtain ⟨hp,hRC,hx0,hx3⟩ := hR
    have he := (div_lt_div_iff₀ hs hx0).mp hh
    have hlt : E0_bsc q (x R)/x R < R := by
      unfold x at he ⊢
      nlinarith
    exact div_le_div_of_nonneg_right (focus_upper hq hq' hx0 hp hRC
      ((div_lt_iff₀ hx0).mp hlt)) (sub_nonneg.mpr hRC.le)

lemma slope_sandwich {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    C_bsc q / loss q ≤ liminf (slopeAt q) (𝓝[<] (C_bsc q)) ∧
    liminf (slopeAt q) (𝓝[<] (C_bsc q)) ≤ limsup (slopeAt q) (𝓝[<] (C_bsc q)) ∧
    limsup (slopeAt q) (𝓝[<] (C_bsc q)) ≤ 2*C_bsc q/V_bsc q := by
  have hc := C_bsc_pos hq hq'
  have hv := V_bsc_pos hq hq'
  have hd := loss_pos hq hq'
  have lo : ∀ b, b < C_bsc q / loss q → ∀ᶠ R in 𝓝[<] (C_bsc q), b ≤ slopeAt q R := by
    intro b hb
    have hm : max 0 (b/C_bsc q) < 1/loss q := by
      rw [max_lt_iff]
      exact ⟨by positivity,(div_lt_div_iff₀ hc hd).mpr (by linarith [(lt_div_iff₀ hd).mp hb])⟩
    obtain ⟨s,hs,hs'⟩ := exists_between hm
    obtain ⟨hp,hb'⟩ := max_lt_iff.mp hs
    obtain ⟨ht,hl,_⟩ := parametric_slope hq hq' hp
    filter_upwards [hl ((lt_div_iff₀ hd).mp hs'), ht.eventually
      (lt_mem_nhds ((div_lt_iff₀' hc).mp hb'))] with R h h'
    exact h'.le.trans h
  have hi : ∀ b, 2*C_bsc q/V_bsc q < b → ∀ᶠ R in 𝓝[<] (C_bsc q), slopeAt q R ≤ b := by
    intro b hb
    obtain ⟨s,hs,hs'⟩ := exists_between ((div_lt_div_iff₀ hv hc).mpr
      (show 2*C_bsc q < b*V_bsc q from (div_lt_iff₀ hv).mp hb))
    obtain ⟨ht,_,hu⟩ := parametric_slope hq hq' ((by positivity : 0 < 2/V_bsc q).trans hs)
    filter_upwards [hu (by linarith [(div_lt_iff₀ hv).mp hs]), ht.eventually
      (gt_mem_nhds ((lt_div_iff₀' hc).mp hs'))] with R h h'
    exact h.trans h'.le
  have hL : IsBoundedUnder (· ≥ ·) (𝓝[<] (C_bsc q)) (slopeAt q) := ⟨0,lo 0 (by positivity)⟩
  have hU : IsBoundedUnder (· ≤ ·) (𝓝[<] (C_bsc q)) (slopeAt q) :=
    ⟨_,hi _ (lt_add_one _)⟩
  exact ⟨le_of_forall_lt_imp_le_of_dense (fun b hb => le_liminf_of_le hU.isCoboundedUnder_ge (lo b hb)),
    liminf_le_limsup hU hL, le_of_forall_gt_imp_ge_of_dense
      (fun b hb => limsup_le_of_le hL.isCoboundedUnder_le (hi b hb))⟩

lemma tanh_at_zero : Tendsto (fun x => Real.tanh x / x) (𝓝[>] 0) (𝓝 1) := by
  simpa [Real.tanh_eq_sinh_div_cosh] using first_order (hasDerivAt_tanh 0)

lemma logCosh_at_zero : Tendsto (fun x => logCosh x / x^2) (𝓝[>] 0) (𝓝 (1/2)) := by
  have hp : Tendsto (fun x => Real.tanh x / (2*x)) (𝓝[>] 0) (𝓝 (1/2)) := by
    refine (tanh_at_zero.div_const 2).congr' (Eventually.of_forall fun x => ?_)
    ring
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := Real.tanh)
    (g' := fun x => 2*x) (Eventually.of_forall hasDerivAt_logCosh) ?_ ?_ ?_ ?_ hp
  · exact Eventually.of_forall fun x => by simpa using! (hasDerivAt_id' x).pow 2
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (mul_pos (by norm_num : (0 : ℝ) < 2) (show 0 < x from hx)).ne'
  · simpa [logCosh] using (hasDerivAt_logCosh 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  · simpa using! ((continuousAt_id (x := (0 : ℝ))).pow 2).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))

def highRatio (q : ℝ) := V_bsc q*C1_bsc q/(V_bsc q*C1_bsc q + 2*(C_bsc q)^2)

lemma ratio_half : Tendsto highRatio (𝓝[<] (1/2)) (𝓝 (4/5)) := by
  have hk : Tendsto kappa (𝓝[<] (1/2)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : ContinuousAt kappa (1/2) := by
        unfold kappa
        fun_prop (disch := norm_num)
      have hh : kappa (1/2) = 0 := by norm_num [kappa]
      simpa only [hh] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1/2)))
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (by norm_num : (0:ℝ)<1/2))] with q h h'
      exact kappa_pos h' h
  have ht := tanh_at_zero.comp hk
  have hc := ht.sub (logCosh_at_zero.comp hk)
  have hv : Tendsto (fun q => ((Real.cosh (kappa q))^2)⁻¹) (𝓝[<] (1/2)) (𝓝 1) := by
    have hh := ((Real.continuous_cosh.continuousAt.tendsto.comp
        (hk.mono_right nhdsWithin_le_nhds)).pow 2).inv₀ (by simp)
    simpa using! hh
  have h1 := hv.mul (ht.const_mul 2)
  have hh := h1.div (h1.add ((hc.pow 2).const_mul 2)) (by norm_num)
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (by norm_num : (0:ℝ)<1/2))] with q h h'
  have hp := kappa_pos h' h
  have hl := log2_pos_denom
  simp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply,
    Function.comp_apply, highRatio,v_hyperbolic h' h,c_hyperbolic h' h,C1_bsc,
    ell_bsc_eq,L_bsc_eq_two_kappa,← tanh_k h' h]
  field_simp

lemma ratio_zero : Tendsto highRatio (𝓝[>] 0) (𝓝 0) := by
  have hx : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hx' : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q ∧ q < 1 :=
    (show ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
  have hc : Tendsto C_bsc (𝓝[>] 0) (𝓝 1) := by
    have hi : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝[Icc 0 1] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hx,hx'.mono fun _ h => ⟨h.1.le,h.2.le⟩⟩
    have hz : binEntropy 0 = 0 := by simp [binEntropy, log2]
    simpa only [hz, sub_zero] using!
      (((continuousOn_binEntropy 0 (show (0:ℝ) ∈ Icc 0 1 by simp)).tendsto.comp hi).const_sub 1)
  have hz : Tendsto (fun q => L_bsc q * q^(1/3:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (hx.const_sub 1).log (by norm_num)
    have hr := hx.rpow_const (p := (1/3:ℝ)) (by norm_num)
    have hl := (h0.mul hr).sub (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1/3))
    simp only [sub_zero, Real.log_one, zero_mul] at hl
    refine hl.congr' ?_
    filter_upwards [hx'] with q h
    simp only [Pi.sub_apply, Pi.mul_apply,L_bsc, Real.log_div (sub_pos.mpr h.2).ne' h.1.ne',sub_mul]
  have hv : Tendsto (fun q => V_bsc q*C1_bsc q) (𝓝[>] 0) (𝓝 0) := by
    have hh := (((hx.const_sub 1).mul ((hx.const_mul 2).const_sub 1)).mul (hz.pow 3)).div_const
      ((Real.log 2)^2)
    norm_num at hh
    refine hh.congr' ?_
    filter_upwards [hx'] with q h
    have he : (q^(1/3:ℝ))^3 = q := by rw [← Real.rpow_mul_natCast h.1.le]; norm_num
    simp only [Pi.mul_apply, Pi.pow_apply, mul_pow,he,V_bsc,C1_bsc,ell_bsc_eq]
    ring
  simpa [highRatio] using! hv.div (hv.add ((hc.pow 2).const_mul 2)) (by norm_num)

lemma slope_comparison {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    (V_bsc q/(2*C_bsc q) + C_bsc q/E0_bsc q 1)⁻¹ < C_bsc q / loss q ∧
    (V_bsc q/(2*C_bsc q) + C_bsc q/C1_bsc q)⁻¹ = C_bsc q / loss q ∧
    C_bsc q / loss q = 2*C_bsc q*C1_bsc q/(V_bsc q*C1_bsc q + 2*(C_bsc q)^2) ∧
    (C_bsc q / loss q)/(2*C_bsc q/V_bsc q) = highRatio q ∧
    highRatio q = (1 + 2*(C_bsc q)^2/(V_bsc q*C1_bsc q))⁻¹ := by
  have hc := C_bsc_pos hq hq'
  have hv := V_bsc_pos hq hq'
  have hd := C1_bsc_pos hq hq'
  have he := (high_domain hq hq' one_pos (by norm_num)).1
  have ht := B_func_le_tangent hq hq' (le_refl 1) (by norm_num : (1:ℝ) ≤ 1+1)
  rw [B_func_one, RParam_one hq hq', ← E0_bsc_eq_B_func hq (by linarith) (by norm_num)] at ht
  have hk := kappa_pos hq hq'
  have hs : C_bsc q < C1_bsc q := by
    rw [c_hyperbolic hq hq',C1_bsc,ell_bsc_eq,L_bsc_eq_two_kappa,← mul_div_assoc,
      div_lt_div_iff_of_pos_right log2_pos_denom,tanh_k hq hq']
    unfold logCosh
    nlinarith [Real.log_pos (Real.one_lt_cosh.mpr hk.ne')]
  have hu : E0_bsc q 1 < C1_bsc q := lt_of_le_of_lt (by unfold C_bsc; linarith) hs
  have heq : (V_bsc q/(2*C_bsc q) + C_bsc q/C1_bsc q)⁻¹ = C_bsc q / loss q := by
    unfold loss
    field_simp
    <;> ring
  refine ⟨?_,heq,?_,?_,?_⟩
  · rw [← heq]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (add_lt_add_right (div_lt_div_of_pos_left hc he hu) _)
  · unfold loss; field_simp <;> ring
  · unfold loss highRatio; field_simp <;> ring
  · unfold highRatio; field_simp <;> ring

end
end InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
