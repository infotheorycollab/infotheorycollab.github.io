import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.CurveSeq

/-!
# One leading edge: advancing along a normal ray
-/

open Filter Topology Metric Set Complex

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

variable {G : ℂ × ℂ → ℂ × ℂ}

/-- The tilt `β` of the ray. -/
lemma exists_tilt {N : Finset (ℝ × ℝ)} (n : ℝ × ℝ) {P T : ℂ} (hP : |P.im| < P.re) (hT : 0 ≤ Et T) :
    ∃ β : ℝ, |β| < 1 ∧ ∀ n' ∈ N, ee n n' ≠ 0 →
      0 < ee n n' ^ 2 * (P.re - β * P.im) - ee n n' * cc n n' * (T.re - β * T.im) := by
  classical
  obtain ⟨b, hb1, hb2⟩ : ∃ b : ℝ, |b| ≤ 1 ∧ T.re - b * T.im = 0 := by
    rw [Et_eq] at hT
    by_cases h : T.im = 0
    · refine ⟨0, by simp, ?_⟩
      have : T.re ^ 2 ≤ 0 := by rw [h] at hT; linarith
      have : T.re = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))
      simp [this]
    · refine ⟨T.re / T.im, ?_, by field_simp; ring⟩
      rw [abs_div, div_le_one (abs_pos.mpr h)]
      exact sq_le_sq.mp (by linarith)
  have hev : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ n' ∈ N, ee n n' ≠ 0 →
      0 < ee n n' ^ 2 * (P.re - (1 - x) * b * P.im) -
        ee n n' * cc n n' * (T.re - (1 - x) * b * T.im) := by
    rw [Filter.eventually_all_finset]; intro n' _
    by_cases he : ee n n' = 0
    · exact Eventually.of_forall fun _ h => absurd he h
    refine nhdsWithin_le_nhds ?_
    have hc : Continuous fun x : ℝ => ee n n' ^ 2 * (P.re - (1 - x) * b * P.im) -
        ee n n' * cc n n' * (T.re - (1 - x) * b * T.im) := by fun_prop
    have h0 : 0 < ee n n' ^ 2 * (P.re - (1 - 0) * b * P.im) -
        ee n n' * cc n n' * (T.re - (1 - 0) * b * T.im) := by
      simp only [sub_zero, one_mul, hb2, mul_zero]
      have : |b * P.im| < P.re := by
        rw [abs_mul]; nlinarith [abs_nonneg P.im, abs_nonneg b]
      have := (abs_lt.mp this).2
      have : 0 < ee n n' ^ 2 := by positivity
      nlinarith
    exact ((hc.tendsto 0).eventually (lt_mem_nhds h0)).mono fun x hx _ => hx
  obtain ⟨x, hx, hx1⟩ := (hev.and (Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1))).exists
  refine ⟨(1 - x) * b, ?_, hx⟩
  rw [abs_mul, abs_of_pos (by linarith [hx1.2])]
  nlinarith [abs_nonneg b, hx1.1, hx1.2]

/-- **Uniform quadratic margin** (eq:gap), in homogeneous form. -/
lemma ray_margin {N : Finset (ℝ × ℝ)} (hN : ∀ n' ∈ N, IsUnitV n') {n : ℝ × ℝ} (hn : n ∈ N)
    {P T : ℂ} (hP : |P.im| < P.re) (hT : 0 ≤ Et T)
    (hun : ∀ n' ∈ N, n' ≠ n → Lexp n' (fr n P T) < Et T) :
    ∃ β : ℝ, |β| < 1 ∧ ∃ η > 0, ∃ δ > 0, ∀ P' T' : ℂ, ‖P' - P‖ < δ → ‖T' - T‖ < δ →
      ∀ l ∈ Icc (0:ℝ) 1,
      let p : ℂ := l * P' + (1 - l) * (1 + β * I)
      let t : ℂ := l * T'
      η ≤ p.re ∧ η ≤ (p ^ 2).re ∧ ∀ n' ∈ N, n' ≠ n → Lexp n' (fr n p t) + η ≤ Et t := by
  classical
  obtain ⟨β, hβ, hmid⟩ := exists_tilt (N := N) n hP hT
  refine ⟨β, hβ, ?_⟩
  let p : (ℂ × ℂ) × ℝ → ℂ := fun x => x.2 * x.1.1 + (1 - x.2) * (1 + β * I)
  let t : (ℂ × ℂ) × ℝ → ℂ := fun x => x.2 * x.1.2
  have hpc : Continuous p := by fun_prop
  have htc : Continuous t := by fun_prop
  obtain ⟨hP1, hP2⟩ := abs_lt.mp hP
  obtain ⟨hb1, hb2⟩ := abs_lt.mp hβ
  have hre : ∀ l ∈ Icc (0:ℝ) 1, |(p ((P, T), l)).im| < (p ((P, T), l)).re := by
    intro l ⟨hl0, hl1⟩
    have pr : (p ((P, T), l)).re = l * P.re + (1 - l) := by simp [p]
    have pi : (p ((P, T), l)).im = l * P.im + (1 - l) * β := by simp [p]
    rw [pr, pi, abs_lt]
    rcases hl0.eq_or_lt with rfl | hl
    · constructor <;> linarith
    · constructor
      · nlinarith [mul_pos hl (sub_pos.mpr hP1),
          mul_nonneg (sub_nonneg.mpr hl1) (by linarith : 0 ≤ 1 + β)]
      · nlinarith [mul_pos hl (sub_pos.mpr hP2), mul_nonneg (sub_nonneg.mpr hl1) (sub_pos.mpr hb2).le]
  obtain ⟨η₁, h1, e1⟩ := unif_pos {()} (fun _ x => (p x).re) (fun _ _ => by fun_prop) (P, T)
    (fun _ _ l hl => (abs_nonneg _).trans_lt (hre l hl))
  obtain ⟨η₂, h2, e2⟩ := unif_pos {()} (fun _ x => (p x ^ 2).re) (fun _ _ => by fun_prop) (P, T)
    (fun _ _ l hl => by
      have := hre l hl
      have h3 : (p ((P, T), l) ^ 2).re = (p ((P, T), l)).re ^ 2 - (p ((P, T), l)).im ^ 2 := by
        simp [sq]
      rw [h3, sub_pos, sq_lt_sq, abs_of_pos ((abs_nonneg _).trans_lt this)]; exact this)
  have hfc : Continuous fun x : (ℂ × ℂ) × ℝ => fr n (p x) (t x) :=
    (continuous_fr n).comp (hpc.prodMk htc)
  obtain ⟨η₃, h3, e3⟩ := unif_pos (N.erase n) (fun n' x => Et (t x) - Lexp n' (fr n (p x) (t x)))
    (fun n' _ => (continuous_Et.comp htc).sub ((continuous_Lexp n').comp hfc)) (P, T)
    (fun n' hn' l hl => by
      obtain ⟨hne, hnN⟩ := Finset.mem_erase.mp hn'
      rw [sub_pos]
      have := ray_margin_aux (cc_ee (hN n hn) (hN n' hnN))
        (cc_eq_neg_one (hN n hn) (hN n' hnN) hne.symm) hP hβ (hmid n' hnN) (T := T)
        (fun hpos => by
          have h4 := hun n' hnN hne
          rw [Lexp_of_nonneg (by rw [pn_fr']; exact hpos.le), tn_fr'] at h4
          exact h4) hl.1 hl.2
      simp only [Lexp, pn_fr', tn_fr']
      exact this)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (e1.and (e2.and e3))
  refine ⟨min η₁ (min η₂ η₃), lt_min h1 (lt_min h2 h3), δ, hδ, fun P' T' hP' hT' l hl => ?_⟩
  obtain ⟨f1, f2, f3⟩ := hball (y := (P', T')) (by
    rw [dist_eq_norm, Prod.norm_def]; exact max_lt hP' hT')
  have g1 := f1 () (by simp) l hl
  have g2 := f2 () (by simp) l hl
  refine ⟨(min_le_left _ _).trans g1, ((min_le_right _ _).trans (min_le_left _ _)).trans g2,
    fun n' hn' hne => ?_⟩
  have g3 := f3 n' (Finset.mem_erase.mpr ⟨hne, hn'⟩) l hl
  have g4 : min η₁ (min η₂ η₃) ≤ η₃ := (min_le_right _ _).trans (min_le_right _ _)
  simp only [p, t] at g3
  linarith

lemma pn_tauC {n : ℝ × ℝ} (c : ℂ) : pn n (c • tauC n) = 0 := by
  simp [pn, tauC]; ring
lemma tn_tauC {n : ℝ × ℝ} (hn : IsUnitV n) (c : ℂ) : tn n (c • tauC n) = c := by
  have : (n.1 : ℂ) ^ 2 + (n.2 : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  simp [tn, tauC]; linear_combination c * this
lemma pn_sub (n s s') : pn n (s - s') = pn n s - pn n s' := by simp [pn]; ring
lemma tn_sub (n s s') : tn n (s - s') = tn n s - tn n s' := by simp [tn]; ring

lemma fr_differentiable (n : ℝ × ℝ) {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) : Differentiable ℂ fun t => fr n (f t) (g t) := by
  unfold fr; fun_prop

/-- Along the sequence, a unique leading edge has a large tangential coordinate in the
Gaussian-growth sector. -/
lemma tangential_large (S : StripData G) {z : ℂ × ℂ} {s r} (h : Realizes (Nonisol G) z s r)
    (hz0 : z ≠ 0) (hQ : 0 < (Qc z).re) {n : ℝ × ℝ} (hn : n ∈ S.N) (hE : 0 ≤ Et (tn n z))
    (hun : ∀ n' ∈ S.N, n' ≠ n → Lexp n' z < Et (tn n z)) (K₀ : ℝ) :
    ∀ᶠ l in atTop, K₀ ≤ ‖tn n (s l)‖ ∧ 3 / 5 * ‖tn n (s l)‖ ≤ |(tn n (s l)).im| := by
  classical
  by_cases hT : tn n z = 0
  · -- the zero tangential limit: use boundedness
    obtain ⟨C, hC, hb⟩ := S.others
    rw [hT] at hun
    have hE0 : Et 0 = 0 := by simp [Et]
    rw [hE0] at hun
    obtain ⟨m, hm0, hm1, hm⟩ : ∃ m < 0, E0 z < m ∧ ∀ n' ∈ S.N, n' ≠ n → Lexp n' z < m := by
      have hEz : E0 z < 0 := by unfold E0; linarith
      rcases (S.N.erase n).eq_empty_or_nonempty with he | hne
      · refine ⟨E0 z / 2, by linarith, by linarith, fun n' hn' h' => ?_⟩
        have : n' ∈ S.N.erase n := Finset.mem_erase.mpr ⟨h', hn'⟩
        rw [he] at this; simp at this
      · set M := (S.N.erase n).sup' hne (fun n' => Lexp n' z)
        have hM : M < 0 := (Finset.sup'_lt_iff _).mpr fun n' hn' =>
          hun n' (Finset.mem_of_mem_erase hn') (Finset.ne_of_mem_erase hn')
        refine ⟨max M (E0 z) / 2, by linarith [max_lt hM hEz], ?_, fun n' hn' h' => ?_⟩
        · have := le_max_right M (E0 z); linarith [max_lt hM hEz]
        · have h1 : Lexp n' z ≤ M :=
            Finset.le_sup' (fun n' => Lexp n' z) (Finset.mem_erase.mpr ⟨h', hn'⟩)
          have := le_max_left M (E0 z); linarith [max_lt hM hEz]
    have a1 : ∀ᶠ l in atTop, ∀ n' ∈ S.N \ {n}, Lexp n' (s l) ≤ m * r l ^ 2 := by
      rw [Filter.eventually_all_finset]; intro n' hn'
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hn'
      exact h.Lexp_le (hm n' hn'.1 hn'.2)
    have hK := S.hK
    set K₁ := max K₀ 0
    set B₁ := S.K * (1 + K₁) * Real.exp (K₁ ^ 2 / 2 + S.K * K₁)
    set B₂ := S.K * Real.exp ((S.K + 1) ^ 2 * 25 / 14)
    have hq := h.top.eventually (quad_dom (neg_pos.mpr hm0) (C * (‖z‖ + 1)))
    filter_upwards [a1, h.E0_le hm1, h.norm_le, hq,
      (h.tendsto_norm hz0).eventually_gt_atTop (C + C + B₁ + B₂)] with l h1 h2 h3 h4 h5
    by_contra hbad
    have h6 := hb {n} (by simpa using hn) (s l) _ h2 h1
    rw [Finset.sum_singleton, (h.mem l).1] at h6
    have h7 : Real.exp (m * r l ^ 2 + C * ‖s l‖) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ C * (‖z‖ + 1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h3 hC]
    set x := ‖tn n (s l)‖ with hx
    have hx0 : 0 ≤ x := norm_nonneg _
    have hsq : x ^ 2 = (tn n (s l)).re ^ 2 + (tn n (s l)).im ^ 2 := by
      rw [hx, Complex.sq_norm, Complex.normSq_apply]; ring
    have hre : |(tn n (s l)).re| ≤ x := Complex.abs_re_le_norm _
    have hJ : ‖S.J n (s l)‖ ≤ B₁ + B₂ := by
      have hB1 : 0 ≤ B₁ := by positivity
      have hB2 : 0 ≤ B₂ := by positivity
      refine (S.rough n hn (s l)).trans ?_
      have hLe := Lexp_le_Et n (s l)
      rw [Et_eq] at hLe
      rw [not_and_or, not_le, not_le] at hbad
      rcases hbad with hbad | hbad
      · have hxK : x ≤ K₁ := hbad.le.trans (le_max_left _ _)
        have : Lexp n (s l) + S.K * |(tn n (s l)).re| ≤ K₁ ^ 2 / 2 + S.K * K₁ := by
          have := mul_le_mul_of_nonneg_left (hre.trans hxK) hK
          nlinarith [sq_nonneg (tn n (s l)).re]
        have : S.K * (1 + x) * Real.exp (Lexp n (s l) + S.K * |(tn n (s l)).re|) ≤ B₁ := by
          simp only [B₁]; gcongr
        linarith
      · have him : (tn n (s l)).im ^ 2 ≤ (3 / 5 * x) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbad.le 2
        have e1 : (1 + x) * Real.exp (Lexp n (s l) + S.K * |(tn n (s l)).re|) ≤
            Real.exp ((S.K + 1) ^ 2 * 25 / 14) := by
          calc _ ≤ Real.exp x * Real.exp (-(7 / 50) * x ^ 2 + S.K * x) := by
                gcongr
                · linarith [Real.add_one_le_exp x]
                · nlinarith
            _ = Real.exp (x + (-(7 / 50) * x ^ 2 + S.K * x)) := (Real.exp_add _ _).symm
            _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x - (S.K + 1) * 25 / 7)])
        have : S.K * (1 + x) * Real.exp (Lexp n (s l) + S.K * |(tn n (s l)).re|) ≤ B₂ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left e1 hK
        linarith
    have h8 := norm_sub_norm_le (s l) (S.J n (s l))
    nlinarith [mul_le_mul_of_nonneg_left h7 hC]
  · -- nonzero tangential limit
    have hTp : 0 < ‖tn n z‖ := norm_pos_iff.mpr hT
    have hlim : 3 / 5 * ‖tn n z‖ < |(tn n z).im| := by
      rw [Et_eq] at hE
      have h4 : ‖tn n z‖ ^ 2 = (tn n z).re ^ 2 + (tn n z).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
      rw [mul_pow, sq_abs]; nlinarith
    filter_upwards [h.gt (H := fun x => ‖tn n x‖) (continuous_tn n).norm (half_lt_self hTp),
      h.gt (H := fun x => |(tn n x).im| - 3 / 5 * ‖tn n x‖)
        ((Complex.continuous_im.comp (continuous_tn n)).abs.sub
          (continuous_const.mul (continuous_tn n).norm)) (sub_pos.mpr hlim),
      (h.top.atTop_mul_const (half_pos hTp)).eventually_ge_atTop K₀] with l c1 c2 c3
    have hr := h.pos l
    have et : tn n (s l) = r l * tn n ((r l)⁻¹ • s l) := by
      conv_lhs => rw [h.eq l, tn_smul]
    rw [et, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.im_ofReal_mul, abs_mul,
      abs_of_pos hr]
    exact ⟨c3.trans (mul_le_mul_of_nonneg_left c1.le hr.le), by nlinarith⟩

/-- **The occupied ray.**  If the circle `|v| = ρ` carries no fixed point for any `u ≥ 0`, then the
disk `|v| < ρ` carries a point of the nonisolated locus for every `u ≥ 0`. -/
lemma ray_occupied (hdisk : HolomorphicDiskTheorem) (hG : Differentiable ℂ G) {n : ℝ × ℝ}
    (hn : IsUnitV n) {p₀ t₀ q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h0 : fr n p₀ t₀ ∈ Nonisol G)
    (hno : ∀ u : ℝ, 0 ≤ u → ∀ v : ℂ, ‖v‖ = ρ →
      G (fr n (p₀ + q * u) (t₀ + v)) ≠ fr n (p₀ + q * u) (t₀ + v)) :
    ∀ u : ℝ, 0 ≤ u → ∃ v : ℂ, ‖v‖ ≤ ρ ∧ fr n (p₀ + q * u) (t₀ + v) ∈ Nonisol G := by
  intro b hb
  set U : Set ℝ := {u | ∃ v : ℂ, ‖v‖ ≤ ρ ∧ fr n (p₀ + q * u) (t₀ + v) ∈ Nonisol G} with hU
  suffices h : Icc 0 b ⊆ U from h ⟨hb, le_rfl⟩
  have hcF : Continuous fun x : ℝ × ℂ => fr n (p₀ + q * x.1) (t₀ + x.2) :=
    (continuous_fr n).comp ((by fun_prop : Continuous fun x : ℝ × ℂ => p₀ + q * (x.1 : ℂ)).prodMk
      (by fun_prop : Continuous fun x : ℝ × ℂ => t₀ + x.2))
  have hcl : IsClosed (U ∩ Icc 0 b) := by
    have hcomp : IsCompact ((Icc (0:ℝ) b ×ˢ closedBall (0:ℂ) ρ) ∩
        (fun x : ℝ × ℂ => fr n (p₀ + q * x.1) (t₀ + x.2)) ⁻¹' Nonisol G) :=
      (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
        ((isClosed_nonisol hG.continuous).preimage hcF)
    have : U ∩ Icc 0 b = Prod.fst '' ((Icc (0:ℝ) b ×ˢ closedBall (0:ℂ) ρ) ∩
        (fun x : ℝ × ℂ => fr n (p₀ + q * x.1) (t₀ + x.2)) ⁻¹' Nonisol G) := by
      ext u; constructor
      · rintro ⟨⟨v, hv, hm⟩, hu⟩
        exact ⟨(u, v), ⟨⟨hu, mem_closedBall_zero_iff.mpr hv⟩, hm⟩, rfl⟩
      · rintro ⟨⟨u', v⟩, ⟨⟨hu, hv⟩, hm⟩, rfl⟩
        exact ⟨⟨v, mem_closedBall_zero_iff.mp hv, hm⟩, hu⟩
    rw [this]; exact (hcomp.image continuous_fst).isClosed
  refine hcl.Icc_subset_of_forall_mem_nhdsWithin ⟨0, by simpa using hρ.le, by simpa using h0⟩ ?_
  rintro u₁ ⟨⟨v₁, hv₁, hm⟩, hu₁⟩
  have hv₁' : ‖v₁‖ < ρ := lt_of_le_of_ne hv₁ fun h => hno u₁ hu₁.1 v₁ h hm.1
  refine nhdsWithin_le_nhds ?_
  set p₁ := p₀ + q * u₁ with hp₁
  obtain ⟨γ, hγ, hγ0, hγX, hγn⟩ := nonisol_disk hdisk hG hm
  have hba : ∀ᶠ w in 𝓝 (0:ℂ), w ∈ ball (0:ℂ) 1 := ball_mem_nhds _ one_pos
  have hγd : ∀ᶠ w in 𝓝 (0:ℂ), DifferentiableAt ℂ γ w := by
    filter_upwards [hba] with w hw using hγ.differentiableAt (isOpen_ball.mem_nhds hw)
  have hγ1 : AnalyticAt ℂ γ 0 := hγ.analyticAt (ball_mem_nhds _ one_pos)
  have hγf : AnalyticAt ℂ (fun w => (γ w).1) 0 := analyticAt_fst.comp hγ1
  have hγs : AnalyticAt ℂ (fun w => (γ w).2) 0 := analyticAt_snd.comp hγ1
  have hpa : AnalyticAt ℂ (fun w => pn n (γ w)) 0 := by
    unfold pn; exact (hγf.mul analyticAt_const).add (hγs.mul analyticAt_const)
  have hta : AnalyticAt ℂ (fun w => tn n (γ w)) 0 := by
    unfold tn; exact (hγs.mul analyticAt_const).sub (hγf.mul analyticAt_const)
  have hp0 : pn n (γ 0) = p₁ := by rw [hγ0, pn_fr hn]
  have ht0 : tn n (γ 0) = t₀ + v₁ := by rw [hγ0, tn_fr hn]
  rcases hpa.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · exfalso
    rcases hta.eventually_constant_or_nhds_le_map_nhds with hc2 | ho2
    · apply hγn
      filter_upwards [hconst, hc2] with w h1 h2
      rw [← fr_pn_tn hn (γ w), h1, h2, hp0, ht0]
    · rw [ht0] at ho2
      have hsol : ∀ᶠ t in 𝓝 (t₀ + v₁), G (fr n p₁ t) - fr n p₁ t = 0 := by
        refine ho2 ?_
        rw [Filter.mem_map]
        filter_upwards [hconst, hba] with w h1 h2
        have h3 : fr n p₁ (tn n (γ w)) = γ w := by
          rw [← hp0, ← h1, fr_pn_tn hn]
        show G (fr n p₁ (tn n (γ w))) - fr n p₁ (tn n (γ w)) = 0
        rw [h3, (hγX w h2).1, sub_self]
      have hent : Differentiable ℂ fun t => G (fr n p₁ t) - fr n p₁ t := by
        have := fr_differentiable n (differentiable_const p₁) differentiable_id
        exact (hG.comp this).sub this
      have hall := (analyticOnNhd_univ_iff_differentiable.mpr hent).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ _) hsol
      have := hall (mem_univ (t₀ + (ρ:ℂ)))
      exact hno u₁ hu₁.1 ρ (by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le])
        (sub_eq_zero.mp this)
  · rw [hp0] at hopen
    have hnear : ∀ᶠ w in 𝓝 (0:ℂ), ‖tn n (γ w) - t₀‖ < ρ ∧ γ w ∈ Nonisol G := by
      have hc : ContinuousAt (fun w => ‖tn n (γ w) - t₀‖) 0 :=
        (hta.continuousAt.sub continuousAt_const).norm
      have : ‖tn n (γ 0) - t₀‖ < ρ := by rw [ht0]; simpa using hv₁'
      filter_upwards [hc.eventually (gt_mem_nhds this), hba] with w h1 h2 using ⟨h1, hγX w h2⟩
    have himg : ∀ᶠ p in 𝓝 p₁, ∃ w, pn n (γ w) = p ∧ ‖tn n (γ w) - t₀‖ < ρ ∧ γ w ∈ Nonisol G := by
      refine hopen ?_
      rw [Filter.mem_map]
      filter_upwards [hnear] with w hw using ⟨w, rfl, hw⟩
    have hcu : Continuous fun u : ℝ => p₀ + q * u := by fun_prop
    filter_upwards [(hcu.tendsto u₁).eventually himg] with u ⟨w, h1, h2, h3⟩
    refine ⟨tn n (γ w) - t₀, h2.le, ?_⟩
    rw [add_sub_cancel, ← h1, fr_pn_tn hn]; exact h3

/-- The final numerical contradiction on the circle. -/
lemma ray_arith {η N C e R B c x : ℝ} (hη : 0 < η) (hR : 0 < R) (h1 : η * N ≤ 2 * (C + 2 * e))
    (h2 : 4 * C ≤ η * N) (h3 : B ≤ c) (h4 : c ≤ R * N + 2 * (C + 2 * e)) (h5 : x ≤ B)
    (h6 : (8 * R / η + 8) * e = x / 2) (hx : 0 < x) : False := by
  have h7 : η * N ≤ 8 * e := by linarith
  have h8 : R * N ≤ 8 * R / η * e := by
    have : R * N = R / η * (η * N) := by field_simp
    rw [this]
    calc _ ≤ R / η * (8 * e) := by gcongr
      _ = _ := by ring
  nlinarith

set_option maxHeartbeats 2000000 in
/-- **A unique leading edge is impossible** when `Re Q(z) > 0`. -/
theorem no_unique_leader (hdisk : HolomorphicDiskTheorem) (hG : Differentiable ℂ G)
    (S : StripData G) {z : ℂ × ℂ} (hz : z ∈ LimDir (Nonisol G)) (hQ : 0 < (Qc z).re)
    {n : ℝ × ℝ} (hn : n ∈ S.N) (h0 : 0 ≤ Lexp n z)
    (hun : ∀ n' ∈ S.N, n' ≠ n → Lexp n' z < Lexp n z) : False := by
  classical
  have hu := S.unit n hn
  obtain ⟨hz0, s₀, r₀, h'⟩ := limDir_realizes hz
  have hp0 : 0 < (pn n z).re := by
    by_contra hneg
    have := Lexp_of_nonpos hu (not_lt.mp hneg)
    have hE : E0 z < 0 := by unfold E0; linarith
    nlinarith [sq_nonneg (pn n z).im]
  have hLE : Lexp n z = Et (tn n z) := Lexp_of_nonneg hp0.le
  rw [hLE] at h0 hun
  have hPc : |(pn n z).im| < (pn n z).re := by
    have := Qc_eq hu z
    have h1 : (Qc z).re = (pn n z).re ^ 2 - (pn n z).im ^ 2 + ((tn n z).re ^ 2 - (tn n z).im ^ 2) := by
      rw [this]; simp [sq]
    rw [Et_eq] at h0
    rw [← abs_of_pos hp0]; exact sq_lt_sq.mp (by linarith)
  obtain ⟨β, hβ, η, hη, δ, hδ, hmarg⟩ := ray_margin S.unit hn hPc h0
    (by rw [fr_pn_tn hu]; exact hun)
  -- orientation, along a subsequence
  obtain ⟨σ, hσ, hfr⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∃ᶠ l in atTop, 0 ≤ σ * (tn n (s₀ l)).im := by
    by_cases hf : ∃ᶠ l in atTop, 0 ≤ (tn n (s₀ l)).im
    · exact ⟨1, Or.inl rfl, by simpa using hf⟩
    · refine ⟨-1, Or.inr rfl, (Filter.not_frequently.mp hf).frequently.mono fun l hl => ?_⟩
      linarith [not_le.mp hl]
  have hσn : ‖(σ:ℂ)‖ = 1 := by rcases hσ with e | e <;> simp [e]
  have hEσ : ∀ t, Et (σ * t) = Et t := fun t => by rcases hσ with e | e <;> simp [e, Et_neg]
  obtain ⟨ψ₁, hψ₁, hsgn₁⟩ := Filter.extraction_of_frequently_atTop hfr
  -- circle subsequence
  obtain ⟨ψ₂, hψ₂, ρ, hρ, c₂, hc₂, hcirc⟩ := circle_lower (S.Zne n hn σ hσ) (S.dpos n hn σ hσ)
    (fun l => σ * tn n (s₀ (ψ₁ l)))
  set s := s₀ ∘ ψ₁ ∘ ψ₂ with hs
  set r := r₀ ∘ ψ₁ ∘ ψ₂ with hr
  have h : Realizes (Nonisol G) z s r := h'.comp (hψ₁.comp hψ₂)
  have hsgn : ∀ l, 0 ≤ σ * (tn n (s l)).im := fun l => hsgn₁ (ψ₂ l)
  set Z := S.Z n σ
  set d := S.d n σ
  -- constants
  obtain ⟨C, hC, hb⟩ := S.others
  obtain ⟨C₁, hC₁, hAl⟩ := Amax_lower (S.Zne n hn σ hσ)
  set R := 2 * (‖z‖ + 1) + 2 * (‖z‖ + 1) + 4 with hR
  have hR0 : 0 < R := by positivity
  set ε := c₂ / (2 * (8 * R / η + 8)) with hε
  have hε0 : 0 < ε := by positivity
  have hεK : (8 * R / η + 8) * ε = c₂ / 2 := by
    have hK' : 8 * R / η + 8 ≠ 0 := by positivity
    rw [hε]; generalize 8 * R / η + 8 = K' at hK' ⊢
    field_simp
  clear_value R ε
  obtain ⟨T₀, hT₀⟩ := S.poles n hn σ hσ (η / R) (by positivity) ε hε0
  -- choose one index
  have b1 := tangential_large S h hz0 hQ hn h0 hun (max 30 (T₀ + 2))
  have b2 : ∀ᶠ l in atTop, ‖((r l)⁻¹ : ℂ) * pn n (s l) - pn n z‖ < δ := by
    have := (((continuous_pn n).tendsto z).comp h.lim)
    rw [tendsto_iff_norm_sub_tendsto_zero] at this
    filter_upwards [this.eventually (gt_mem_nhds hδ)] with l hl
    simpa [Function.comp, pn_smul] using hl
  have b3 : ∀ᶠ l in atTop, ‖((r l)⁻¹ : ℂ) * tn n (s l) - tn n z‖ < δ / 2 := by
    have := (((continuous_tn n).tendsto z).comp h.lim)
    rw [tendsto_iff_norm_sub_tendsto_zero] at this
    filter_upwards [this.eventually (gt_mem_nhds (half_pos hδ))] with l hl
    simpa [Function.comp, tn_smul] using hl
  have b4 := h.top.eventually_ge_atTop (max 1 (max (5 / δ) (4 * (C + 1) / η)))
  have b5 : ∀ᶠ l in atTop, ∀ N, r l ≤ N →
      C * R * N + C * R ≤ η / 4 * N ^ 2 ∧
      Real.log (C + 1) - Real.log ε + (C₁ * R + C₁ * R + C₁) * N + (C₁ * R + C₁ * R + C₁) ≤
        η / 4 * N ^ 2 := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((quad_dom (show 0 < η / 4 by positivity) (C * R)).and
      (quad_dom (show 0 < η / 4 by positivity)
        (C₁ * R + C₁ * R + C₁ + |Real.log (C + 1)| + |Real.log ε|)))
    filter_upwards [h.top.eventually_ge_atTop (max N₁ 0)] with l hl N hN
    have hN0 : 0 ≤ N := (le_max_right _ _).trans (hl.trans hN)
    obtain ⟨g1, g2⟩ := hN₁ N ((le_max_left _ _).trans (hl.trans hN))
    refine ⟨g1, le_trans ?_ g2⟩
    have := le_abs_self (Real.log (C + 1))
    have := neg_abs_le (Real.log ε)
    nlinarith [mul_nonneg (abs_nonneg (Real.log (C + 1))) hN0,
      mul_nonneg (abs_nonneg (Real.log ε)) hN0]
  obtain ⟨l, ⟨a1, a1'⟩, a2, a3, a4, a5, a6, a7⟩ :=
    (b1.and (b2.and (b3.and (b4.and (b5.and (hcirc.and h.norm_le)))))).exists
  have a6 : ∀ v : ℂ, ‖v‖ = ρ → c₂ * Amax Z (σ * tn n (s l) + v) ≤
    ‖Bsum Z d (σ * tn n (s l) + v)‖ := a6
  set p₀ := pn n (s l) with hp₀
  set t₀ := tn n (s l) with ht₀
  have hrl : 1 ≤ r l := (le_max_left _ _).trans a4
  have hrl0 : 0 < r l := by linarith
  have hrδ : 5 / δ ≤ r l := ((le_max_left _ _).trans (le_max_right _ _)).trans a4
  have hrC : 4 * (C + 1) / η ≤ r l := ((le_max_right _ _).trans (le_max_right _ _)).trans a4
  have ht30 : 30 ≤ ‖t₀‖ := (le_max_left _ _).trans a1
  have htT : T₀ + 2 ≤ ‖t₀‖ := (le_max_right _ _).trans a1
  have hσim : 3 / 5 * ‖t₀‖ ≤ σ * t₀.im := by
    refine a1'.trans (le_of_eq ?_)
    rw [← abs_of_nonneg (hsgn l), abs_mul]
    have : |σ| = 1 := by rcases hσ with e | e <;> simp [e]
    rw [this, one_mul]
  have hσre : ∀ v : ℂ, |σ * v.im| ≤ ‖v‖ := fun v => by
    rw [abs_mul]; rcases hσ with e | e <;> simp [e, Complex.abs_im_le_norm v]
  set q : ℂ := 1 + β * I with hq
  -- everything about the points of the ray
  have hpt : ∀ u : ℝ, 0 ≤ u → ∀ v : ℂ, ‖v‖ ≤ 2 →
      let p := p₀ + q * u
      let t := t₀ + v
      let N := r l + u
      η * N ≤ p.re ∧ ‖fr n p t‖ ≤ R * N ∧ ‖t‖ ≤ R * N ∧
      ‖G (fr n p t) - S.J n (fr n p t)‖ ≤ C + C * Real.exp (Et t - η / 4 * N ^ 2) := by
    intro u hu0 v hv p t N
    have hN : 0 < N := by positivity
    have hN1 : r l ≤ N := by simp only [N]; linarith
    set lam : ℝ := r l / N with hlam
    have hlam1 : lam ∈ Icc (0:ℝ) 1 := ⟨by positivity, by rw [hlam, div_le_one hN]; exact hN1⟩
    have hrc : ((r l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hrl0.ne'
    have hNc : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hv' : ‖((r l)⁻¹ : ℂ) * (t₀ + v) - tn n z‖ < δ := by
      have : ((r l)⁻¹ : ℂ) * (t₀ + v) - tn n z =
        (((r l)⁻¹ : ℂ) * t₀ - tn n z) + ((r l)⁻¹ : ℂ) * v := by ring
      rw [this]
      refine (norm_add_le _ _).trans_lt ?_
      have h3 : ‖((r l)⁻¹ : ℂ) * v‖ < δ / 2 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hrl0.le, inv_mul_eq_div,
          div_lt_iff₀ hrl0]
        rw [div_le_iff₀ hδ] at hrδ
        linarith
      linarith
    obtain ⟨m1, m2, m3⟩ := hmarg _ _ a2 hv' lam hlam1
    have hpN : p = N * ((lam:ℂ) * (((r l)⁻¹ : ℂ) * p₀) + (1 - lam) * (1 + β * I)) := by
      simp only [p, hlam, hq]; push_cast; field_simp; simp only [N]; push_cast; ring
    have htN : t = N * ((lam:ℂ) * (((r l)⁻¹ : ℂ) * (t₀ + v))) := by
      simp only [t, hlam]; push_cast; field_simp
    have hN2 : 0 < N ^ 2 := by positivity
    have k1 : η * N ≤ p.re := by
      rw [hpN, Complex.re_ofReal_mul]; nlinarith
    have k2 : η * N ^ 2 ≤ (p ^ 2).re := by
      rw [hpN, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]; nlinarith
    have k3 : ∀ n' ∈ S.N, n' ≠ n → Lexp n' (fr n p t) ≤ Et t - η * N ^ 2 := by
      intro n' hn' hne
      have := m3 n' hn' hne
      rw [hpN, htN, fr_smul, Lexp_smul _ hN.le, Et_mul]
      nlinarith
    have hsl : ‖s l‖ ≤ (‖z‖ + 1) * N := a7.trans (by gcongr)
    have hq2 : ‖q‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_one, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]
      linarith
    have huN : u ≤ N := by simp only [N]; linarith
    have hNge : 1 ≤ N := hrl.trans hN1
    have k4 : ‖p‖ ≤ (2 * (‖z‖ + 1) + 2) * N := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0]
      have := norm_pn_le hu (s l)
      nlinarith
    have k5 : ‖t‖ ≤ (2 * (‖z‖ + 1) + 2) * N := by
      refine (norm_add_le _ _).trans ?_
      have := norm_tn_le hu (s l)
      nlinarith
    have k6 : ‖fr n p t‖ ≤ R * N := (norm_fr_le hu p t).trans (by rw [hR]; linarith)
    have k7 : ‖t‖ ≤ R * N :=
      k5.trans (mul_le_mul_of_nonneg_right (by rw [hR]; linarith [norm_nonneg z]) hN.le)
    refine ⟨k1, k6, k7, ?_⟩
    have hE : E0 (fr n p t) ≤ Et t - η / 2 * N ^ 2 := by
      rw [E0_eq hu, tn_fr hu, pn_fr hu]; linarith
    have := hb {n} (by simpa using hn) (fr n p t) (Et t - η / 2 * N ^ 2) hE (by
      intro n' hn'
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hn'
      have := k3 n' hn'.1 hn'.2
      nlinarith)
    rw [Finset.sum_singleton] at this
    refine this.trans ?_
    have h9 := (a5 N hN1).1
    have h10 := mul_le_mul_of_nonneg_left k6 hC
    have h11 : 0 ≤ C * R := by positivity
    have : Real.exp (Et t - η / 2 * N ^ 2 + C * ‖fr n p t‖) ≤ Real.exp (Et t - η / 4 * N ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left this hC]
  -- no fixed points on the circle
  have hno : ∀ u : ℝ, 0 ≤ u → ∀ v : ℂ, ‖v‖ = ρ →
      G (fr n (p₀ + q * u) (t₀ + v)) ≠ fr n (p₀ + q * u) (t₀ + v) := by
    intro u hu0 v hv hfix
    have hv2 : ‖v‖ ≤ 2 := hv.le.trans hρ.2.le
    obtain ⟨k1, k2, k3, k4⟩ := hpt u hu0 v hv2
    set p := p₀ + q * u
    set t := t₀ + v
    set N := r l + u
    have hN1 : r l ≤ N := by simp only [N]; linarith
    have hN0 : 0 < N := by linarith
    set A := Amax Z (σ * t) with hA
    have hA0 : 0 < A := Amax_pos (S.Zne n hn σ hσ) _
    set B := Bsum Z d (σ * t) with hB
    have hBA : c₂ * A ≤ ‖B‖ := by
      have := a6 (σ * v) (by rw [norm_mul, hσn, one_mul, hv])
      rwa [← mul_add] at this
    -- remaining terms are at most `C + ε A`
    have hrem : C * Real.exp (Et t - η / 4 * N ^ 2) ≤ ε * A := by
      have h1 := hAl (σ * t)
      rw [hEσ, norm_mul, hσn, one_mul] at h1
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hε0.le)
      have h2 := (a5 N hN1).2
      have h3 : C₁ * (1 + ‖t‖) ≤ C₁ * (1 + R * N) := by gcongr
      have h4 : Real.log (C + 1) + (Et t - η / 4 * N ^ 2) ≤
          Real.log ε + (Et t - C₁ * (1 + ‖t‖)) := by
        have : 0 ≤ C₁ * R := by positivity
        nlinarith [mul_nonneg this hN0.le, mul_nonneg hC₁ hN0.le]
      calc _ ≤ (C + 1) * Real.exp (Et t - η / 4 * N ^ 2) := by gcongr; linarith
        _ = Real.exp (Real.log (C + 1) + (Et t - η / 4 * N ^ 2)) := by
            rw [Real.exp_add, Real.exp_log (by positivity)]
        _ ≤ Real.exp (Real.log ε + (Et t - C₁ * (1 + ‖t‖))) := Real.exp_le_exp.mpr h4
        _ = _ := by rw [Real.exp_add, Real.exp_log hε0]
    have hpol := hT₀ (fr n p t) (by
        rw [tn_fr hu]
        have := norm_sub_le t v
        simp only [t, add_sub_cancel_right] at this
        simp only [t]; linarith)
      (by
        rw [pn_fr hu]; refine le_trans ?_ k1
        calc η / R * ‖fr n p t‖ ≤ η / R * (R * N) := by gcongr
          _ = η * N := by field_simp)
      (by
        rw [tn_fr hu]
        have h1 : ‖t‖ ≤ ‖t₀‖ + ‖v‖ := norm_add_le _ _
        have h2 : σ * t.im = σ * t₀.im + σ * v.im := by simp [t]; ring
        have h3 := (abs_le.mp (hσre v)).1
        rw [h2]; linarith)
    rw [tn_fr hu] at hpol
    set c := I * (√(2 * Real.pi) : ℝ) * σ * B with hc
    have hdiff : ‖fr n p t - c • tauC n‖ ≤ C + 2 * ε * A := by
      have e1 : fr n p t - c • tauC n = (G (fr n p t) - S.J n (fr n p t)) +
          (S.J n (fr n p t) - c • tauC n) := by rw [hfix]; abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      linarith
    have hpp := norm_pn_le hu (fr n p t - c • tauC n)
    rw [pn_sub, pn_fr hu, pn_tauC, sub_zero] at hpp
    have htt := norm_tn_le hu (fr n p t - c • tauC n)
    rw [tn_sub, tn_fr hu, tn_tauC hu] at htt
    have hNA : η * N ≤ 2 * (C + 2 * ε * A) := k1.trans ((Complex.re_le_norm p).trans (by linarith))
    have hNC : 4 * C ≤ η * N := by
      rw [div_le_iff₀ hη] at hrC
      nlinarith
    have hBn : ‖B‖ ≤ ‖c‖ := by
      rw [hc, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, hσn, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith only [one_le_sqrt_two_pi, norm_nonneg B]
    have hcn : ‖c‖ ≤ R * N + 2 * (C + 2 * ε * A) := by
      have := norm_sub_norm_le c t
      rw [norm_sub_rev] at this
      linarith only [this, htt, k3, hdiff]
    exact ray_arith hη hR0 (e := ε * A) (by rw [← mul_assoc]; exact hNA) hNC hBn
      (by rw [← mul_assoc]; exact hcn) hBA (by rw [← mul_assoc, hεK]; ring) (mul_pos hc₂ hA0)
  -- the whole ray is occupied, contradicting boundedness of `G` there
  have hocc := ray_occupied hdisk hG hu (by linarith [hρ.1] : 0 < ρ) (q := q)
    (by rw [hp₀, ht₀, fr_pn_tn hu]; exact h.mem l) hno
  set R₁ := ‖t₀‖ + 2 with hR₁
  have hR₁0 : 0 ≤ R₁ := by positivity
  have hK := S.hK
  set B₁ := C + C * Real.exp (R₁ ^ 2 / 2) + S.K * (1 + R₁) * Real.exp (R₁ ^ 2 / 2 + S.K * R₁)
  have hB₁ : 0 ≤ B₁ := by positivity
  obtain ⟨v, hv, hX⟩ := hocc ((2 * B₁ + 1) / η) (by positivity)
  obtain ⟨k1, -, -, k4⟩ := hpt ((2 * B₁ + 1) / η) (by positivity) v (hv.trans hρ.2.le)
  set u := (2 * B₁ + 1) / η
  set p := p₀ + q * u
  set t := t₀ + v
  have ht : ‖t‖ ≤ R₁ := (norm_add_le _ _).trans (by rw [hR₁]; linarith [hv.trans hρ.2.le])
  have hEt : Et t ≤ R₁ ^ 2 / 2 := by
    rw [Et_eq]
    have h4 : ‖t‖ ^ 2 = t.re ^ 2 + t.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [sq_nonneg t.re, pow_le_pow_left₀ (norm_nonneg t) ht 2]
  have hJ := S.rough n hn (fr n p t)
  have hL := Lexp_le_Et n (fr n p t)
  rw [tn_fr hu] at hJ hL
  have hJ' : ‖S.J n (fr n p t)‖ ≤ S.K * (1 + R₁) * Real.exp (R₁ ^ 2 / 2 + S.K * R₁) := by
    refine hJ.trans ?_
    gcongr
    · exact hL.trans hEt
    · exact (Complex.abs_re_le_norm t).trans ht
  have hGb : ‖fr n p t‖ ≤ B₁ := by
    have e1 : fr n p t = (G (fr n p t) - S.J n (fr n p t)) + S.J n (fr n p t) := by
      rw [hX.1]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have : Real.exp (Et t - η / 4 * (r l + u) ^ 2) ≤ Real.exp (R₁ ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (r l + u)])
    have := mul_le_mul_of_nonneg_left this hC
    simp only [B₁]; linarith
  have h1 := norm_pn_le hu (fr n p t)
  rw [pn_fr hu] at h1
  have h2 : η * (r l + u) ≤ 2 * B₁ := k1.trans ((Complex.re_le_norm p).trans (by linarith))
  have h3 : η * u = 2 * B₁ + 1 := by simp only [u]; field_simp
  nlinarith

end InfoTheory.PaperProofs.PolygonalGaussianSupport
