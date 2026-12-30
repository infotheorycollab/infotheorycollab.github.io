import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.ScalarAlgebra

/-!
# Scalar reverse-KL comparison at unlimited seed rate

The limiting comparison is an actual limit of the optimized values.
Clipping variance ratios to one keeps the minimum unchanged, including
when the communication rate is zero.
-/
open Set Filter Topology
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness
variable {R Rc P γ : ℝ}

noncomputable def rklLimit (R γ : ℝ) :=
  1 + γ - 2 * Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * R))) * γ)

theorem scalarRklOptInf_attained (R : ℝ) (hP : 0 ≤ P) :
    ∃ γ, (0 < γ ∧ phi2 γ ≤ P) ∧ scalarRklOptInf R P = rklLimit R γ := by
  obtain ⟨hc,hn⟩ := phi2_sublevel_compact hP
  have h : Continuous (rklLimit R) := by unfold rklLimit;fun_prop
  obtain ⟨γ,hγ,hm⟩ := hc.exists_isMinOn hn h.continuousOn
  refine ⟨γ,hγ,le_antisymm (csInf_le (hc.image h).bddBelow ⟨γ,hγ,rfl⟩)
    (le_csInf (hn.image _) ?_)⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hm hx

theorem scalarRklOptInf_variance (_hR : 0 ≤ R) (hP : 0 ≤ P)
    (hγ : 0 < γ) (hp : phi2 γ ≤ P) (hmin : scalarRklOptInf R P = rklLimit R γ) :
    1 - (2:ℝ)^(-(2*R)) ≤ γ := by
  let A := 1-(2:ℝ)^(-(2*R))
  have ha : A ≤ 1 := sub_le_self _ (by positivity)
  by_contra! h
  have h' : γ < A := h
  have ha' := hγ.trans h'
  have hpa := (phi2_strictAntiOn.antitoneOn ⟨hγ,h'.le.trans ha⟩ ⟨ha',ha⟩ h'.le).trans hp
  obtain ⟨hc,_⟩ := phi2_sublevel_compact hP
  have hf : Continuous (rklLimit R) := by unfold rklLimit;fun_prop
  have hle : scalarRklOptInf R P ≤ rklLimit R A :=
    csInf_le (hc.image hf).bddBelow ⟨A,⟨ha',hpa⟩,rfl⟩
  rw [hmin] at hle
  change 1+γ-2*Real.sqrt (A*γ) ≤ 1+A-2*Real.sqrt (A*A) at hle
  rw [Real.sqrt_mul_self ha'.le,Real.sqrt_mul ha'.le] at hle
  have hpos := sq_pos_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hγ.le h'))
  nlinarith only [hle,hpos,Real.sq_sqrt ha'.le,Real.sq_sqrt hγ.le]

lemma rkl_pointwise_limit (R P γ : ℝ) :
    Tendsto (fun Rc => rklF R Rc P γ) atTop (𝓝 (rklLimit R γ)) := by
  have ht : Tendsto (fun x : ℝ => -(2*(R+x+P))) atTop atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (-b/2-R-P)] with x hx
    linarith
  have he := (tendsto_rpow_atBot_of_base_gt_one (2:ℝ) (by norm_num)).comp ht
  have hg : Tendsto (fun Rc => rklG (R+Rc) P γ) atTop (𝓝 γ) := by
    simpa only [rklG,Function.comp_def,mul_zero,sub_zero] using
      ((he.const_mul (Real.exp (γ-1))).const_sub γ)
  exact (((hg.const_mul (1-(2:ℝ)^(-(2*R)))).sqrt).const_mul 2).const_sub (1+γ)

theorem scalarRklOpt_limit (hR : 0 ≤ R) (hP : 0 ≤ P) :
    Tendsto (fun Rc => scalarRklOpt R Rc P) atTop (𝓝 (scalarRklOptInf R P)) := by
  obtain ⟨γ,hγ,hm⟩ := scalarRklOptInf_attained R hP
  obtain ⟨hc,hn⟩ := phi2_sublevel_compact hP
  have hA : 0 ≤ 1-(2:ℝ)^(-(2*R)) := sub_nonneg.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  have hf : Continuous (rklLimit R) := by unfold rklLimit;fun_prop
  have hupper := rkl_pointwise_limit R P γ
  rw [← hm] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro Rc
    refine le_csInf (hn.image _) ?_
    rintro _ ⟨x,hx,rfl⟩
    have hle : scalarRklOptInf R P ≤ rklLimit R x :=
      csInf_le (hc.image hf).bddBelow ⟨x,hx,rfl⟩
    refine hle.trans ?_
    have hg : rklG (R+Rc) P x ≤ x := sub_le_self _ (by positivity)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg hA)) (by norm_num)) _
  · intro Rc
    have h : Continuous (rklF R Rc P) := by unfold rklF rklG;fun_prop
    exact csInf_le (hc.image h).bddBelow ⟨γ,hγ,rfl⟩

theorem scalarRkl_clip (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ P)
    (hγ : 0 < γ) (hp : phi2 γ ≤ P) (h : 1 ≤ γ) :
    rklF R Rc P 1 ≤ rklF R Rc P γ := by
  let A := 1-(2:ℝ)^(-(2*R))
  have hA : 0 ≤ A := sub_nonneg.mpr
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  let B := rklG (R+Rc) P 1
  have hb : A ≤ B := by
    unfold A B rklG
    rw [sub_self,Real.exp_zero,one_mul]
    exact sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) _
  have hl : A ≤ Real.sqrt (A*B) := by
    have hh := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb hA)
    rwa [Real.sqrt_mul_self hA] at hh
  have hg : rklG (R+Rc) P γ ≤ B+(γ-1) := by
    have he : 1 ≤ Real.exp (γ-1) := Real.one_le_exp_iff.mpr (by linarith)
    unfold B rklG
    rw [sub_self,Real.exp_zero]
    linarith only [mul_le_mul_of_nonneg_right he
      (by positivity : 0 ≤ (2:ℝ)^(-(2*(R+Rc+P))))]
  have hc := Real.sq_sqrt (mul_nonneg hA (rklG_nonneg hγ (add_nonneg hR hRc) hp))
  have hd := Real.sq_sqrt (mul_nonneg hA (hA.trans hb))
  change 1+1-2*Real.sqrt (A*B) ≤ 1+γ-2*Real.sqrt (A*rklG (R+Rc) P γ)
  have he : Real.sqrt (A*rklG (R+Rc) P γ) ≤ Real.sqrt (A*B)+(γ-1)/2 := by
    apply le_of_sq_le_sq _ (by have := Real.sqrt_nonneg (A*B);linarith)
    nlinarith only [hc,hd,mul_le_mul_of_nonneg_left hg hA,
      mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h),sq_nonneg (γ-1)]
  linarith

theorem scalarRklOpt_clipped (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hP : 0 ≤ P) :
    scalarRklOpt R Rc P =
      sInf (rklF R Rc P '' {γ : ℝ | 0 < γ ∧ phi2 γ ≤ P ∧ γ ≤ 1}) := by
  obtain ⟨hc,hn⟩ := phi2_sublevel_compact hP
  have hf : Continuous (rklF R Rc P) := by unfold rklF rklG;fun_prop
  let Z := {γ : ℝ | 0 < γ ∧ phi2 γ ≤ P ∧ γ ≤ 1}
  have hz : Z.Nonempty := ⟨1,one_pos,by rwa [phi2_one],le_rfl⟩
  have hsub : Z ⊆ {γ : ℝ | 0 < γ ∧ phi2 γ ≤ P} := fun _ h => ⟨h.1,h.2.1⟩
  have hb := (hc.image hf).bddBelow
  have hB := hb.mono (Set.image_mono hsub)
  refine le_antisymm (le_csInf (hz.image _) ?_) (le_csInf (hn.image _) ?_)
  · rintro _ ⟨x,hx,rfl⟩
    exact csInf_le hb ⟨x,hsub hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    rcases le_total x 1 with h | h
    · exact csInf_le hB ⟨x,⟨hx.1,hx.2,h⟩,rfl⟩
    exact (csInf_le hB ⟨1,⟨one_pos,by rwa [phi2_one],le_rfl⟩,rfl⟩).trans
      (scalarRkl_clip hR hRc hP hx.1 hx.2 h)


end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
