import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.PathShift

/-!
# The uniform residue expansion of the tangential integral
-/

open Filter Topology Metric Set Complex MeasureTheory
open scoped Interval

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {r : ℝ} {V : Finset (ℝ × ℝ)} {L r₀ : ℝ}

lemma isCompact_Rc (L h : ℝ) : IsCompact (Rc L h) := by
  have : Rc L h = Icc (-L) L ×ℂ Icc 0 h := by
    ext w; simp only [Rc, mem_ofPred_eq, mem_reProdIm, mem_Icc, abs_le]
  rw [this]; exact isCompact_Icc.reProdIm isCompact_Icc

/-- Data of a raised ceiling for the edge `n`: the zeros below it and the residue formula. -/
structure Ceil (μ : Measure (ℝ × ℝ)) (V : Finset (ℝ × ℝ)) (L : ℝ) (n : ℝ × ℝ) (h : ℝ)
    (Z : Finset ℂ) (d : ℂ → ℕ) (C₁ : ℝ) : Prop where
  hpos : 0 < h
  ne : Z.Nonempty
  dpos : ∀ a ∈ Z, 0 < d a
  inside : ∀ a ∈ Z, |a.re| < L / 2 ∧ 0 < a.im ∧ a.im < h
  zeros : ∀ w ∈ Rc L h, DD μ V n (fun _ => 1) w = 0 ↔ w ∈ Z
  C0 : 0 ≤ C₁
  lower : ∀ t, Real.exp (Et t - C₁ * (1 + ‖t‖)) ≤ Amax Z t
  high : L + C₁ + 1 ≤ h / 2
  fac : ∀ a ∈ Z, ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ q a ≠ 0 ∧
    ∀ w, DD μ V n (fun _ => 1) w = (w - a) ^ d a * q w
  res : ∀ g : ℂ → ℂ, Differentiable ℂ g →
    RI L h (fun w => g w * (deriv (DD μ V n fun _ => 1) w / DD μ V n (fun _ => 1) w)) =
      2 * Real.pi * I * ∑ a ∈ Z, (d a : ℂ) * g a

lemma exists_ceil (H : Hull μ V) (T : Tube μ V L r₀) {n : ℝ × ℝ} (hn : n ∈ edges V) {w₁ : ℂ}
    (h1 : DD μ V n (fun _ => 1) w₁ = 0) (h2 : 0 < w₁.im) (h3 : |w₁.re| ≤ 2 * L) :
    ∃ h Z d C₁, Ceil μ V L n h Z d C₁ := by
  classical
  have hL := T.Lpos
  set D := DD μ V n fun _ => 1 with hD
  have hDd : Differentiable ℂ D := DD_differentiable _ _
  obtain ⟨C₁, hC₁, hlow⟩ := Amax_lower (Z := {w₁}) (Finset.singleton_nonempty _)
  set h' := max w₁.im (2 * (L + C₁ + 1)) with hh'
  have h0 : D 0 ≠ 0 := DD_ne H T hn (by simp; positivity) (Or.inl (by simp))
  have hfin := finite_zeros hDd h0 (isCompact_Rc L (h' + 1))
  obtain ⟨h, hh1, hh2⟩ : ∃ h ∈ Ioo h' (h' + 1),
      h ∉ Complex.im '' {z ∈ Rc L (h' + 1) | D z = 0} :=
    ((Ioo_infinite (lt_add_one h')).sdiff (hfin.image _)).nonempty
  have hhp : 0 < h := h2.trans_le (le_max_left _ _) |>.trans hh1.1
  have hsub : Rc L h ⊆ Rc L (h' + 1) := fun w hw => ⟨hw.1, hw.2.1, hw.2.2.trans hh1.2.le⟩
  have hfin' : {z ∈ Rc L h | D z = 0}.Finite := hfin.subset fun z hz => ⟨hsub hz.1, hz.2⟩
  set Z := hfin'.toFinset with hZ
  have hmem : ∀ w ∈ Rc L h, D w = 0 ↔ w ∈ Z := fun w hw => by
    rw [hZ, Set.Finite.mem_toFinset]; exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩
  have hin : ∀ a ∈ Z, |a.re| < L / 2 ∧ 0 < a.im ∧ a.im < h := fun a ha => by
    rw [hZ, Set.Finite.mem_toFinset] at ha
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := ha
    refine ⟨?_, lt_of_le_of_ne a2 fun h5 => ?_, lt_of_le_of_ne a3 fun h5 => ?_⟩
    · by_contra hcon
      exact DD_ne H T hn (by linarith) (Or.inr (not_lt.mp hcon)) a4
    · exact DD_ne H T hn (by linarith) (Or.inl h5.symm) a4
    · exact hh2 ⟨a, ⟨hsub ⟨a1, a2, a3⟩, a4⟩, h5⟩
  have hw₁ : w₁ ∈ Z := by
    refine (hmem w₁ ⟨?_, h2.le, ((le_max_left _ _).trans hh1.1.le)⟩).mp h1
    by_contra hcon
    exact DD_ne H T hn h3 (Or.inr (by linarith [not_le.mp hcon])) h1
  obtain ⟨d, hd, hfac, hres⟩ := arg_principle_fac hL hhp hDd hmem fun a ha =>
    ⟨(hin a ha).1.trans (by linarith), (hin a ha).2⟩
  refine ⟨h, Z, d, C₁, hhp, ⟨w₁, hw₁⟩, hd, hin, hmem, hC₁, fun t => (hlow t).trans ?_, ?_, hfac, hres⟩
  · exact Amax_le (Amax_pos ⟨w₁, hw₁⟩ t).le fun w hw => by
      rw [Finset.mem_singleton.mp hw]; exact le_Amax hw₁ t
  · have := (le_max_right w₁.im (2 * (L + C₁ + 1))).trans hh1.1.le
    linarith

/-! ### The quotient on the compact set away from the zeros -/

/-- The part of the rectangle at distance at least `ρ` from the zeros. -/
def Kaway (L h : ℝ) (Z : Finset ℂ) (ρ : ℝ) : Set ℂ := {w | w ∈ Rc L h ∧ ∀ a ∈ Z, ρ ≤ ‖w - a‖}

lemma isCompact_Kaway (L h : ℝ) (Z : Finset ℂ) (ρ : ℝ) : IsCompact (Kaway L h Z ρ) := by
  have h1 : IsClosed {w : ℂ | ∀ a ∈ Z, ρ ≤ ‖w - a‖} := by
    have : {w : ℂ | ∀ a ∈ Z, ρ ≤ ‖w - a‖} = ⋂ a ∈ Z, {w | ρ ≤ ‖w - a‖} := by ext; simp
    rw [this]
    exact isClosed_biInter fun a _ => isClosed_le continuous_const (by fun_prop)
  exact (isCompact_Rc L h).inter_right h1

lemma mg_one (z : ℂ × ℂ) : MM μ z = Mg μ (fun _ => ((1:ℝ) : ℂ)) z := by unfold MM; simp

lemma quot_approx' (hμ : Bdd μ r) {δ : ℝ} (hδ : 0 < δ)
    (happ : ∀ n ∈ edges V, ∀ g : ℝ × ℝ → ℝ,
      Continuous g → ∀ C : ℝ, 0 ≤ C → (∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → |g x| ≤ C) →
      ∀ z w : ℂ, 0 ≤ z.re →
      ‖cexp (-(hh V n * z)) * Mg μ (fun x => (g x : ℂ)) (fr n z w) - DD μ V n g w‖ ≤
        C * Real.exp (-(δ * z.re) + 2 * r * |w.re|)) (T : Tube μ V L r₀) {n : ℝ × ℝ}
    (hn : n ∈ edges V) {h : ℝ} {Z : Finset ℂ} {d : ℂ → ℕ} {C₁ : ℝ} (Q : Ceil μ V L n h Z d C₁)
    {ρ : ℝ} (hρ : 0 < ρ) {g : ℝ × ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → |g x| ≤ C) :
    ∃ C₂ ≥ 0, ∃ X₀, ∀ z : ℂ, X₀ ≤ z.re →
      ∀ w ∈ Kaway L h Z ρ, MM μ (fr n z w) ≠ 0 ∧
        ‖qq μ (fun x => (g x : ℂ)) (fr n z w) - DD μ V n g w / DD μ V n (fun _ => 1) w‖ ≤
          C₂ * Real.exp (-(δ * z.re)) := by
  have hL := T.Lpos
  have hr := bdd_nonneg hμ
  set D := DD μ V n fun _ => 1 with hD
  set Dg := DD μ V n g with hDg
  have cD : Continuous D := (DD_differentiable _ _).continuous
  have cDg : Continuous Dg := (DD_differentiable _ _).continuous
  have hK := isCompact_Kaway L h Z ρ
  have hne : ∀ w ∈ Kaway L h Z ρ, 0 < ‖D w‖ := fun w hw => norm_pos_iff.mpr fun h0 => by
    have := hw.2 w ((Q.zeros w hw.1).mp h0)
    rw [sub_self, norm_zero] at this; linarith
  obtain ⟨c, hc, hcD⟩ := hK.exists_forall_le' cD.norm.continuousOn hne
  obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn cD.continuousOn
  obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn cDg.continuousOn
  set B := max (max B1 B2) 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  set E := Real.exp (2 * r * L) with hE
  have hE0 : 0 < E := Real.exp_pos _
  obtain ⟨X₁, hX₁⟩ : ∃ X₁, ∀ x ≥ X₁, E * Real.exp (-(δ * x)) ≤ c / 2 := by
    have ht : Tendsto (fun x : ℝ => E * Real.exp (-(δ * x))) atTop (𝓝 (E * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul _
    rw [mul_zero] at ht
    exact eventually_atTop.mp ((ht.eventually (gt_mem_nhds (half_pos hc))).mono fun x hx => hx.le)
  refine ⟨(C * E * B + E * B) / (c / 2 * c), by positivity,
    max X₁ 0, fun z hz w hw => ?_⟩
  have hz0 : 0 ≤ z.re := (le_max_right _ _).trans hz
  have hx := hX₁ z.re ((le_max_left _ _).trans hz)
  set y := Real.exp (-(δ * z.re)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hEw : Real.exp (-(δ * z.re) + 2 * r * |w.re|) ≤ E * y := by
    rw [hE, hy, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hw.1.1 (by positivity : 0 ≤ 2 * r)
    linarith
  set N := cexp (-(hh V n * z)) * MM μ (fr n z w) with hN
  set Ng := cexp (-(hh V n * z)) * Mg μ (fun x => (g x : ℂ)) (fr n z w) with hNg
  have a1 : ‖N - D w‖ ≤ E * y := by
    have := happ n hn (fun _ => 1) continuous_const 1 zero_le_one (by simp) z w hz0
    rw [← mg_one, one_mul] at this
    exact this.trans hEw
  have a2 : ‖Ng - Dg w‖ ≤ C * (E * y) :=
    (happ n hn g hg C hC0 hC z w hz0).trans (mul_le_mul_of_nonneg_left hEw hC0)
  have hcw := hcD w hw
  have a3 : c / 2 ≤ ‖N‖ := by
    have := norm_sub_norm_le (D w) N
    rw [norm_sub_rev] at this; linarith
  have hN0 : N ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hc) a3)
  have hM0 : MM μ (fr n z w) ≠ 0 := fun h0 => hN0 (by rw [hN, h0, mul_zero])
  have hDw : D w ≠ 0 := norm_pos_iff.mp (hc.trans_le hcw)
  refine ⟨hM0, ?_⟩
  have hq : qq μ (fun x => (g x : ℂ)) (fr n z w) = Ng / N := by
    rw [qq, hN, hNg, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  have e : Ng / N - Dg w / D w = ((Ng - Dg w) * D w - (N - D w) * Dg w) / (N * D w) := by
    field_simp; ring
  rw [hq, e, norm_div, norm_mul]
  have b1 : ‖D w‖ ≤ B := (hB1 w hw).trans ((le_max_left _ _).trans (le_max_left _ _))
  have b2 : ‖Dg w‖ ≤ B := (hB2 w hw).trans ((le_max_right _ _).trans (le_max_left _ _))
  have num : ‖(Ng - Dg w) * D w - (N - D w) * Dg w‖ ≤ (C * E * B + E * B) * y := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have c1 := mul_le_mul a2 b1 (norm_nonneg _) (by positivity)
    have c2 := mul_le_mul a1 b2 (norm_nonneg _) (by positivity)
    linarith
  have den : c / 2 * c ≤ ‖N‖ * ‖D w‖ := mul_le_mul a3 hcw hc.le (norm_nonneg _)
  calc _ ≤ (C * E * B + E * B) * y / (c / 2 * c) := by gcongr
    _ = _ := by ring

/-! ### Cutting out the poles -/

lemma exists_eta (Z : Finset ℂ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ η : ℂ → ℝ, ContDiff ℝ 1 η ∧
    (∀ w, (∃ a ∈ Z, ‖w - a‖ < ρ) → η w = 0) ∧
    (∀ w, (∀ a ∈ Z, 2 * ρ ≤ ‖w - a‖) → η w = 1) := by
  let b : ∀ a : ℂ, ContDiffBump a := fun a => ⟨ρ, 2 * ρ, hρ, by linarith⟩
  refine ⟨fun w => ∏ a ∈ Z, (1 - b a w), ?_, ?_, ?_⟩
  · exact contDiff_prod fun a _ => contDiff_const.sub (b a).contDiff
  · rintro w ⟨a, ha, h⟩
    refine Finset.prod_eq_zero ha ?_
    rw [(b a).one_of_mem_closedBall (by rw [mem_closedBall, dist_eq_norm]; exact h.le), sub_self]
  · intro w hw
    refine Finset.prod_eq_one fun a ha => ?_
    rw [(b a).zero_of_le_dist (by rw [dist_eq_norm]; exact hw a ha), sub_zero]

/-- Green's formula for a holomorphic function multiplied by the cutoff. -/
lemma RI_eta {L h : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) (Z : Finset ℂ) {ρ : ℝ}
    {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (h0 : ∀ w, (∃ a ∈ Z, ‖w - a‖ < ρ) → η w = 0)
    (h1 : ∀ w, (∀ a ∈ Z, 2 * ρ ≤ ‖w - a‖) → η w = 1) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ w ∈ Rc L h, ‖fderiv ℝ η w‖ ≤ K) {k : ℂ → ℂ}
    (hk : ∀ w ∈ Kaway L h Z ρ, DifferentiableAt ℂ k w) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ w ∈ Kaway L h Z ρ, (∃ a ∈ Z, ‖w - a‖ ≤ 2 * ρ) → ‖k w‖ ≤ S)
    (hb : ∀ w ∈ Rb L h, ∀ a ∈ Z, 2 * ρ ≤ ‖w - a‖) :
    ‖RI L h k‖ ≤ 2 * K * S * h * (2 * L) := by
  set Ψ : ℂ → ℂ := fun w => (η w : ℂ) * k w with hΨ
  have hηd : ∀ w, HasFDerivAt η (fderiv ℝ η w) w := fun w =>
    (hη.differentiable one_ne_zero w).hasFDerivAt
  have near : ∀ w, (∃ a ∈ Z, ‖w - a‖ < ρ) → Ψ =ᶠ[𝓝 w] fun _ => 0 := by
    rintro w ⟨a, ha, hwa⟩
    filter_upwards [(isOpen_lt (by fun_prop : Continuous fun w : ℂ => ‖w - a‖)
      continuous_const).mem_nhds hwa] with x hx
    simp only [hΨ, h0 x ⟨a, ha, hx⟩]; simp
  have far : ∀ w ∈ Kaway L h Z ρ, HasFDerivAt Ψ
      ((η w : ℂ) • (fderiv ℂ k w).restrictScalars ℝ +
        (Complex.ofRealCLM.comp (fderiv ℝ η w)).smulRight (k w)) w := by
    intro w hw
    have a1 : HasFDerivAt (fun w => (η w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ η w)) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w (hηd w)
    have a2 := (hk w hw).hasFDerivAt.restrictScalars ℝ
    exact a1.mul' a2 |>.congr_fderiv (by ext; simp; ring)
  have cases : ∀ w ∈ Rc L h, (∃ a ∈ Z, ‖w - a‖ < ρ) ∨ w ∈ Kaway L h Z ρ := fun w hw => by
    by_cases hc : ∃ a ∈ Z, ‖w - a‖ < ρ
    · exact Or.inl hc
    · push Not at hc; exact Or.inr ⟨hw, hc⟩
  have hdiff : DifferentiableOn ℝ Ψ (Rc L h) := fun w hw => by
    rcases cases w hw with hc | hc
    · exact ((differentiableAt_const (0:ℂ)).congr_of_eventuallyEq
        (near w hc)).differentiableWithinAt
    · exact (far w hc).differentiableAt.differentiableWithinAt
  have hbd : ∀ w ∈ Rc L h, ‖I • fderiv ℝ Ψ w 1 - fderiv ℝ Ψ w I‖ ≤ 2 * K * S := by
    intro w hw
    rcases cases w hw with hc | hc
    · rw [(near w hc).fderiv_eq]; simp; positivity
    · rw [(far w hc).fderiv]
      have e : I • ((η w : ℂ) • (fderiv ℂ k w).restrictScalars ℝ +
          (Complex.ofRealCLM.comp (fderiv ℝ η w)).smulRight (k w)) 1 -
          ((η w : ℂ) • (fderiv ℂ k w).restrictScalars ℝ +
          (Complex.ofRealCLM.comp (fderiv ℝ η w)).smulRight (k w)) I =
          (I * (fderiv ℝ η w 1 : ℝ) - (fderiv ℝ η w I : ℝ)) * k w := by
        have : fderiv ℂ k w I = I * fderiv ℂ k w 1 := by
          have := (fderiv ℂ k w).map_smul I 1
          simpa using this
        simp [this]; ring
      rw [e, norm_mul]
      by_cases hn : ∃ a ∈ Z, ‖w - a‖ ≤ 2 * ρ
      · have b1 : ‖I * ((fderiv ℝ η w 1 : ℝ) : ℂ) - ((fderiv ℝ η w I : ℝ) : ℂ)‖ ≤ 2 * K := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_I, one_mul, Complex.norm_real, Complex.norm_real]
          have c1 := (fderiv ℝ η w).le_opNorm 1
          have c2 := (fderiv ℝ η w).le_opNorm I
          rw [norm_one, mul_one] at c1
          rw [norm_I, mul_one] at c2
          linarith [hK w hw]
        exact mul_le_mul b1 (hS w hc hn) (norm_nonneg _) (by positivity)
      · push Not at hn
        have : η =ᶠ[𝓝 w] fun _ => 1 := by
          have ho : IsOpen {x : ℂ | ∀ a ∈ Z, 2 * ρ < ‖x - a‖} := by
            have : {x : ℂ | ∀ a ∈ Z, 2 * ρ < ‖x - a‖} = ⋂ a ∈ Z, {x | 2 * ρ < ‖x - a‖} := by
              ext; simp
            rw [this]
            exact isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (by fun_prop)
          filter_upwards [ho.mem_nhds hn] with x hx using h1 x fun a ha => (hx a ha).le
        rw [this.fderiv_eq]; simp; positivity
  have hint : IntegrableOn (fun z => I • fderiv ℝ Ψ z 1 - fderiv ℝ Ψ z I) (Rc L h) := by
    refine Measure.integrableOn_of_bounded (M := 2 * K * S) (isCompact_Rc L h).measure_lt_top.ne
      ?_ ?_
    · exact (((measurable_fderiv_apply_const ℝ Ψ 1).const_smul I).sub
        (measurable_fderiv_apply_const ℝ Ψ I)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (isCompact_Rc L h).measurableSet] with w hw using hbd w hw
  have key := RI_green hL hh hdiff hint hbd
  have e : RI L h k = RI L h Ψ := RI_congr hL hh fun w hw => by
    simp only [hΨ, h1 w (hb w hw)]; simp
  rw [e]; exact key

end InfoTheory.PaperProofs.PolygonalGaussianSupport
