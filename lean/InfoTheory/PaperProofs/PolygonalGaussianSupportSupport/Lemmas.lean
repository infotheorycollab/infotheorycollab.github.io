import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.TheoremTwo

/-!
# Lemmas 1 and 2 in their printed form
-/

open Filter Topology Metric Set Complex MeasureTheory
open scoped Interval ContDiff

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {r : ℝ} {V : Finset (ℝ × ℝ)} {L r₀ : ℝ}

/-- One component of the integrand of (eq:strip): `m` weighted by the Gaussian along the path
`γ(u) = u + i χ(u) Im t`, `-L ≤ u ≤ L`. -/
noncomputable def pathI (q : ℂ × ℂ → ℂ) (χ : ℝ → ℝ) (L : ℝ) (n : ℝ × ℝ) (z t : ℂ) : ℂ :=
  ∫ u in Icc (-L) L, cexp (-((u + I * χ u * t.im) - t) ^ 2 / 2) *
    q (fr n z (u + I * χ u * t.im)) * (1 + I * deriv χ u * t.im)

/-- The half-strip integral `I_j(s)` of (eq:strip) for the edge with outward unit normal `n`; its
two components use the two components of the posterior mean `m`. -/
noncomputable def stripI (μ : Measure (ℝ × ℝ)) (χ : ℝ → ℝ) (L r₁ : ℝ) (n : ℝ × ℝ) (s : ℂ × ℂ) :
    ℂ × ℂ :=
  ((2 * Real.pi : ℂ)⁻¹ * ∫ v in Ioi r₁, (Real.exp (-(v - (pn n s).re) ^ 2 / 2) : ℂ) *
      pathI (fun z => (mm μ z).1) χ L n (v + I * (pn n s).im) (tn n s),
    (2 * Real.pi : ℂ)⁻¹ * ∫ v in Ioi r₁, (Real.exp (-(v - (pn n s).re) ^ 2 / 2) : ℂ) *
      pathI (fun z => (mm μ z).2) χ L n (v + I * (pn n s).im) (tn n s))

/-- The cutoff of Lemma 1. -/
structure IsCutoff (χ : ℝ → ℝ) (L : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  even : ∀ u, χ (-u) = χ u
  range : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1
  core : ∀ u, |u| ≤ L / 2 → χ u = 0
  ends : ∀ u, 3 * L / 4 ≤ |u| → χ u = 1

/-- A cutoff datum whose tangential part comes from an even smooth function. -/
lemma exists_cut_even (hL : 0 < L) (hr : 0 < r₀) :
    ∃ (c : Cut L r₀) (χ : ℝ → ℝ), IsCutoff χ L ∧ (∀ u, c.θ.f u = 1 - χ u) ∧
      ∀ u, c.θ.f' u = -deriv χ u := by
  obtain ⟨c₀⟩ := exists_cut hL hr
  set a := 5 * L / 8 with ha
  set b := 3 * L / 4 with hb
  have ha0 : 0 < a := by positivity
  have hab : a < b := by rw [ha, hb]; linarith
  have hd : 0 < b ^ 2 - a ^ 2 := by nlinarith
  set g : ℝ → ℝ := fun u => Real.smoothTransition ((b ^ 2 - u ^ 2) / (b ^ 2 - a ^ 2)) with hg
  have hs : ContDiff ℝ ∞ g := by
    have h : ContDiff ℝ ∞ fun u : ℝ => (b ^ 2 - u ^ 2) / (b ^ 2 - a ^ 2) := by fun_prop
    exact Real.smoothTransition.contDiff.comp h
  have h1 : ∀ u, |u| ≤ a → g u = 1 := fun u hu => by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ hd]
    have := sq_le_sq' (by linarith [neg_abs_le u]) ((le_abs_self u).trans hu)
    linarith
  have h0 : ∀ u, b ≤ |u| → g u = 0 := fun u hu => by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hd.le)
    have hb0 : 0 ≤ b := ha0.le.trans hab.le
    have : b ^ 2 ≤ |u| ^ 2 := by gcongr
    rw [sq_abs] at this; linarith
  have d1 : ∀ u, |u| < a → deriv g u = 0 := fun u hu =>
    deriv_zero_of_eq_on (isOpen_lt continuous_abs continuous_const)
      (fun w (hw : |w| < a) => h1 w hw.le) hu
  have d0 : ∀ u, b < |u| → deriv g u = 0 := fun u hu =>
    deriv_zero_of_eq_on (isOpen_lt continuous_const continuous_abs)
      (fun w (hw : b < |w|) => h0 w hw.le) hu
  have hbd : ∀ u, 0 ≤ g u ∧ g u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨φ, e1, e2⟩ := exists_S1 (by have := contDiff_infty.mp hs 3; exact_mod_cast this) (a := b) d0 (K := 1)
    fun u => by rw [abs_of_nonneg (hbd u).1]; exact (hbd u).2
  refine ⟨{ c₀ with
      θ := φ
      θ01 := by rw [e1]; exact hbd
      θ1 := by rw [e1]; exact h1
      θ0 := by rw [e1]; exact h0
      dθ1 := by rw [e2]; exact d1
      dθ0 := by rw [e2]; exact d0 }, fun u => 1 - g u, ⟨contDiff_const.sub hs, fun u => ?_,
      fun u => ⟨by linarith [(hbd u).2], by linarith [(hbd u).1]⟩,
      fun u hu => by rw [h1 u (by rw [ha]; linarith), sub_self], fun u hu => by
        rw [h0 u hu, sub_zero]⟩, fun u => ?_, fun u => ?_⟩
  · simp [hg]
  · show φ.f u = _; rw [e1]; ring
  · show φ.f' u = _; rw [e2, deriv_const_sub, neg_neg]

lemma stripI_eq (c : Cut L r₀) {χ : ℝ → ℝ} (h1 : ∀ u, c.θ.f u = 1 - χ u)
    (h2 : ∀ u, c.θ.f' u = -deriv χ u) (n : ℝ × ℝ) (s : ℂ × ℂ) :
    stripI μ χ L (R2 L r₀) n s =
      (JJ μ c n (fun x => (x.1 : ℂ)) s, JJ μ c n (fun x => (x.2 : ℂ)) s) := by
  have g1 : ∀ t u, gam c t u = u + I * χ u * t.im := fun t u => by
    unfold gam; rw [h1]; push_cast; ring
  have g2 : ∀ t u, gam' c t u = 1 + I * deriv χ u * t.im := fun t u => by
    unfold gam'; rw [h2]; push_cast; ring
  have k : ∀ g z t, Jin μ c n g z t = pathI (qq μ g) χ L n z t := fun g z t => by
    unfold Jin pathI kin
    simp only [g1, g2]
  unfold stripI JJ
  simp only [k]
  rfl

/-! ### All zeros of the edge sums lie in a vertical strip -/

lemma ES_strip {ι : Type*} {F : Finset ι} {a lam : ι → ℝ} {i₀ : ι} (hi : i₀ ∈ F) (ha : 0 < a i₀)
    (hlam : ∀ i ∈ F, i ≠ i₀ → lam i < lam i₀) : ∃ B : ℝ, ∀ w : ℂ, B ≤ w.re → ES F a lam w ≠ 0 := by
  classical
  have hlim : Tendsto (fun x : ℝ => ∑ i ∈ F.erase i₀, |a i| * Real.exp ((lam i - lam i₀) * x))
      atTop (𝓝 (∑ i ∈ F.erase i₀, |a i| * 0)) := by
    refine tendsto_finsetSum _ fun i hi' => Tendsto.const_mul _ ?_
    have h := hlam i (Finset.mem_of_mem_erase hi') (Finset.ne_of_mem_erase hi')
    exact Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : lam i - lam i₀ < 0))
  simp only [mul_zero, Finset.sum_const_zero] at hlim
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds ha))
  refine ⟨B, fun w hw h0 => ?_⟩
  have h1 := hB w.re hw
  have e : (a i₀ : ℂ) * cexp (w * lam i₀) =
      -∑ i ∈ F.erase i₀, (a i : ℂ) * cexp (w * lam i) := by
    rw [ES, ← Finset.add_sum_erase _ _ hi] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hn : ∀ i, ‖(a i : ℂ) * cexp (w * lam i)‖ = |a i| * Real.exp (w.re * lam i) := fun i => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]; simp
  have h2 : a i₀ * Real.exp (w.re * lam i₀) ≤
      ∑ i ∈ F.erase i₀, |a i| * Real.exp (w.re * lam i) := by
    have h3 := congrArg norm e
    rw [hn, abs_of_pos ha, norm_neg] at h3
    rw [h3]
    exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => hn i))
  have h3 : ∑ i ∈ F.erase i₀, |a i| * Real.exp (w.re * lam i) =
      (∑ i ∈ F.erase i₀, |a i| * Real.exp ((lam i - lam i₀) * w.re)) *
        Real.exp (w.re * lam i₀) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [h3] at h2
  exact absurd (le_of_mul_le_mul_right h2 (Real.exp_pos _)) (not_le.mpr h1)

/-- The zeros of `D_j` lie in a vertical strip. -/
lemma DD_strip (H : Hull μ V) {n : ℝ × ℝ} (hn : n ∈ edges V) :
    ∃ B : ℝ, ∀ w : ℂ, DD μ V n (fun _ => 1) w = 0 → |w.re| ≤ B := by
  classical
  have hu := (edge_two hn).1
  have hne : (face V n).Nonempty := by
    obtain ⟨v, hv, h⟩ := face_nonempty hn
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, h⟩⟩
  have hinj : ∀ x ∈ face V n, ∀ y ∈ face V n, dot (tr n) x = dot (tr n) y → x = y :=
    fun x hx y hy h => by
      have e1 := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      obtain ⟨a1, a2⟩ := coord_lin hu x
      obtain ⟨b1, b2⟩ := coord_lin hu y
      exact Prod.ext (by rw [a1, b1, e1, h]) (by rw [a2, b2, e1, h])
  have hpos : ∀ x ∈ face V n, 0 < μ.real {x} * gw x * 1 := fun x hx => by
    have := H.atom x (Finset.mem_filter.mp hx).1
    have := gw_pos x
    positivity
  obtain ⟨p, hp, hpm⟩ := (face V n).exists_max_image (fun x => dot (tr n) x) hne
  obtain ⟨q, hq, hqm⟩ := (face V n).exists_min_image (fun x => dot (tr n) x) hne
  obtain ⟨B₁, hB₁⟩ := ES_strip (a := fun x => μ.real {x} * gw x * 1)
    (lam := fun x => dot (tr n) x) hp (hpos p hp) fun x hx hxp =>
      lt_of_le_of_ne (hpm x hx) fun h => hxp (hinj x hx p hp h)
  obtain ⟨B₂, hB₂⟩ := ES_strip (a := fun x => μ.real {x} * gw x * 1)
    (lam := fun x => -dot (tr n) x) hq (hpos q hq) fun x hx hxq =>
      neg_lt_neg (lt_of_le_of_ne (hqm x hx) fun h => hxq (hinj x hx q hq h.symm))
  refine ⟨max B₁ B₂, fun w hw => ?_⟩
  by_contra hcon
  rw [not_le, max_lt_iff] at hcon
  rcases abs_cases w.re with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hcon
  · exact hB₁ w hcon.1.le hw
  · refine hB₂ (-w) (by simpa using hcon.2.le) ?_
    rw [← hw]
    unfold DD ES
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast; ring_nf

/-! ### Multiplicities -/

lemma order_eq {D q : ℂ → ℂ} {a : ℂ} {k : ℕ} (hq : Differentiable ℂ q) (h0 : q a ≠ 0)
    (h : ∀ w, D w = (w - a) ^ k * q w) : analyticOrderNatAt D a = k := by
  have hD : Differentiable ℂ D := by rw [funext h]; fun_prop
  have h1 : analyticOrderAt D a = (k : ℕ∞) :=
    (hD.analyticAt a).analyticOrderAt_eq_natCast.mpr
      ⟨q, hq.analyticAt a, h0, Eventually.of_forall fun z => by rw [h, smul_eq_mul]⟩
  rw [analyticOrderNatAt, h1]; rfl

lemma order_reflect {D q : ℂ → ℂ} {a : ℂ} {k : ℕ} (hq : Differentiable ℂ q) (h0 : q a ≠ 0)
    (h : ∀ w, D w = (w - a) ^ k * q w) (hs : ∀ w, D (star w) = star (D w)) :
    analyticOrderNatAt (fun w => D (-w)) (-star a) = k := by
  have hq' : Differentiable ℂ fun w => star (q (star w)) := fun w => by
    have := (hq (star w)).star_star
    rwa [star_star] at this
  refine order_eq (q := fun w => (-1) ^ k * star (q (star (-w))))
    ((hq'.comp differentiable_neg).const_mul _) ?_ fun w => ?_
  · refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
    rw [neg_neg, star_star]
    exact star_ne_zero.mpr h0
  · have h1 : D (-w) = star (D (star (-w))) := by rw [hs, star_star]
    show D (-w) = _
    rw [h1, h, star_mul', star_pow, star_sub, star_star, ← mul_assoc, ← mul_pow]
    congr 2; ring

/-! ### The printed statements -/

/-- The conclusion of **Lemma 1** for a width `L`, a base `r₁`, a constant `C` and a cutoff `χ`:
the decomposition (eq:decomp) and the bound (eq:rough). -/
structure StripDecomposition (μ : Measure (ℝ × ℝ)) (E : Finset (ℝ × ℝ)) (χ : ℝ → ℝ)
    (L r₁ C : ℝ) : Prop where
  Lpos : 0 < L
  rpos : 0 < r₁
  Cpos : 0 < C
  cutoff : IsCutoff χ L
  decomposition : ∀ s, ‖GG μ s - ∑ n ∈ E, stripI μ χ L r₁ n s‖ ≤
    C + C * (1 + ‖s‖) ^ 2 * Real.exp (E0 s + C * ‖s‖)
  rough : ∀ n ∈ E, ∀ s, ‖stripI μ χ L r₁ n s‖ ≤
    C * (1 + ‖tn n s‖) * Real.exp (Lexp n s + L * |(tn n s).re|)

/-- The conclusion of **Lemma 2** for the edge with normal `n` and the tangent orientation `σ = ±1`:
with `Z` the zeros of `w ↦ D_j(σw)` of imaginary part in `(0, H₀)` and `d` their multiplicities,
(eq:AB) and the uniform expansion (eq:poles). -/
structure ResidueExpansion (μ : Measure (ℝ × ℝ)) (D : ℂ → ℂ) (χ : ℝ → ℝ) (L r₁ : ℝ) (n : ℝ × ℝ)
    (σ : ℝ) (H₀ C₁ : ℝ) (Z : Finset ℂ) (d : ℂ → ℕ) : Prop where
  nonempty : Z.Nonempty
  zeros : ∀ w, w ∈ Z ↔ D (σ * w) = 0 ∧ 0 < w.im ∧ w.im < H₀
  ceiling : ∀ w : ℂ, w.im = H₀ → D (σ * w) ≠ 0
  mult : ∀ w ∈ Z, d w = analyticOrderNatAt (fun w => D (σ * w)) w
  lower : ∀ t, Real.exp (Et t - C₁ * (1 + ‖t‖)) ≤ Amax Z t
  high : L + C₁ + 1 ≤ H₀ / 2
  expansion : ∀ c > 0, ∀ ε > 0, ∃ T₀ : ℝ, ∀ s, T₀ ≤ ‖tn n s‖ → c * ‖s‖ ≤ (pn n s).re →
    ‖tn n s‖ / 2 ≤ σ * (tn n s).im →
    ‖stripI μ χ L r₁ n s - (I * (√(2 * Real.pi) : ℝ) * σ * Bsum Z d (σ * tn n s)) • tauC n‖ ≤
      ε * Amax Z (σ * tn n s)

lemma mem_Zm {Z : Finset ℂ} {w : ℂ} : w ∈ Zm Z ↔ -star w ∈ Z := by
  unfold Zm
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨-star w, h, by simp⟩

lemma JJ_pair_conj (c : Cut L r₀) (n : ℝ × ℝ) (s : ℂ × ℂ) :
    ((JJ μ c n (fun x => (x.1 : ℂ)) (star s), JJ μ c n (fun x => (x.2 : ℂ)) (star s)) : ℂ × ℂ) =
      star (JJ μ c n (fun x => (x.1 : ℂ)) s, JJ μ c n (fun x => (x.2 : ℂ)) s) :=
  Prod.ext (JJ_conj c n (g := fun x => x.1) s) (JJ_conj c n (g := fun x => x.2) s)

set_option maxHeartbeats 1000000 in
/-- **Lemmas 1 and 2.**  Under the hypothesis of Theorem 2, there are a width `L`, a base `r₁`, a
constant `C` and an even smooth cutoff `χ` for which the averaged posterior mean decomposes into
the half-strip integrals of the edges, with (eq:decomp) and (eq:rough); and for these same integrals
the residue expansion (eq:poles) holds for each edge and each orientation of its tangent, uniformly
for `Re p ≥ c|s|`, for every `c > 0`. -/
theorem strip_and_poles (h : PolygonSupport μ) : ∃ (χ : ℝ → ℝ) (L r₁ C : ℝ),
    StripDecomposition μ (edges h.finite.toFinset) χ L r₁ C ∧
    ∀ n ∈ edges h.finite.toFinset, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∃ (H₀ C₁ : ℝ) (Z : Finset ℂ)
      (d : ℂ → ℕ), ResidueExpansion μ (DD μ h.finite.toFinset n fun _ => 1) χ L r₁ n σ H₀ C₁ Z d := by
  classical
  have H := h.hull
  set V := h.finite.toFinset
  obtain ⟨r, hμ⟩ := H.bdd
  have hr := bdd_nonneg hμ
  have hz : ∀ n, ∃ (w : ℂ) (B : ℝ), n ∈ edges V → (0 < w.im ∧ DD μ V n (fun _ => 1) w = 0) ∧
      ∀ w : ℂ, DD μ V n (fun _ => 1) w = 0 → |w.re| ≤ B := fun n => by
    by_cases hn : n ∈ edges V
    · obtain ⟨w, hw⟩ := DD_exists_zero H hn
      obtain ⟨B, hB⟩ := DD_strip H hn
      exact ⟨w, B, fun _ => ⟨hw, hB⟩⟩
    · exact ⟨0, 0, fun h => absurd h hn⟩
  choose w₁ B hwB using hz
  obtain ⟨L₀, -, hL₀⟩ := finite_bound (edges V) fun n => B n
  obtain ⟨L, r₀, hLL, T⟩ := exists_tube H L₀
  have hL := T.Lpos; have hr0 := T.rpos
  obtain ⟨c, χ, hχ, e1, e2⟩ := exists_cut_even hL hr0
  have hR2 : 0 < R2 L r₀ := by unfold R2; positivity
  have b1 : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → |x.1| ≤ r := fun x hx => by
    linarith [abs_nonneg x.2]
  have b2 : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → |x.2| ≤ r := fun x hx => by
    linarith [abs_nonneg x.1]
  have b1' : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖(x.1 : ℂ)‖ ≤ r := fun x hx => by
    rw [Complex.norm_real]; exact b1 x hx
  have b2' : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖(x.2 : ℂ)‖ ≤ r := fun x hx => by
    rw [Complex.norm_real]; exact b2 x hx
  obtain ⟨K₁, hK₁, hdec⟩ := decomp hμ T c hr (V := V)
  obtain ⟨K₂, hK₂, hrough⟩ := JJ_rough hμ T c hr (V := V)
  refine ⟨χ, L, R2 L r₀, K₁ + K₂ + 1, ⟨hL, hR2, by positivity, hχ, fun s => ?_, fun n hn s => ?_⟩,
    fun n hn σ hσ => ?_⟩
  · simp only [stripI_eq c e1 e2]
    have h1 := hdec _ (by fun_prop) b1' s
    have h2 := hdec _ (by fun_prop) b2' s
    have hs := norm_nonneg s
    have hle : K₁ + K₁ * (1 + ‖s‖) ^ 2 * Real.exp (E0 s + K₁ * ‖s‖) ≤
        (K₁ + K₂ + 1) + (K₁ + K₂ + 1) * (1 + ‖s‖) ^ 2 *
          Real.exp (E0 s + (K₁ + K₂ + 1) * ‖s‖) := by
      have : K₁ ≤ K₁ + K₂ + 1 := by linarith
      gcongr
    rw [Prod.norm_def]
    refine max_le (le_trans (le_of_eq ?_) (h1.trans hle)) (le_trans (le_of_eq ?_) (h2.trans hle))
    · simp only [Prod.fst_sub, Prod.fst_sum, GG]
    · simp only [Prod.snd_sub, Prod.snd_sum, GG]
  · rw [stripI_eq c e1 e2]
    have hle : K₂ * (1 + ‖tn n s‖) * Real.exp (Lexp n s + L * |(tn n s).re|) ≤
        (K₁ + K₂ + 1) * (1 + ‖tn n s‖) * Real.exp (Lexp n s + L * |(tn n s).re|) := by
      have : K₂ ≤ K₁ + K₂ + 1 := by linarith
      gcongr
    exact max_le ((hrough n hn _ b1' s).trans hle) ((hrough n hn _ b2' s).trans hle)
  · have hu := (edge_two hn).1
    obtain ⟨⟨hw1, hw2⟩, hB⟩ := hwB n hn
    have hBL : ∀ w : ℂ, DD μ V n (fun _ => 1) w = 0 → |w.re| ≤ L := fun w hw =>
      (hB w hw).trans ((hL₀ n hn).trans hLL)
    obtain ⟨H₀, Z, d, C₁, Q⟩ := exists_ceil H T hn hw2 hw1 ((hBL _ hw2).trans (by linarith))
    have hup : ∀ k > 0, ∀ ε > 0, ∃ T₀ : ℝ, ∀ s, T₀ ≤ ‖tn n s‖ →
        k * ‖s‖ ≤ (pn n s).re → ‖tn n s‖ / 2 ≤ (tn n s).im →
        ‖stripI μ χ L (R2 L r₀) n s -
          (I * (√(2 * Real.pi) : ℝ) * Bsum Z d (tn n s)) • tauC n‖ ≤ ε * Amax Z (tn n s) := by
      intro k hk ε hε
      obtain ⟨T₁, h1⟩ := JJ_limit H hμ T c hn Q (g := fun x => x.1) continuous_fst hr b1
        (fun x => (coord_lin hu x).1) hk hε
      obtain ⟨T₂, h2⟩ := JJ_limit H hμ T c hn Q (g := fun x => x.2) continuous_snd hr b2
        (fun x => (coord_lin hu x).2) hk hε
      refine ⟨max T₁ T₂, fun s hs hp hi => ?_⟩
      have a1 := h1 s ((le_max_left _ _).trans hs) hp hi
      have a2 := h2 s ((le_max_right _ _).trans hs) hp hi
      rw [stripI_eq c e1 e2, Prod.norm_def]
      refine max_le (le_trans (le_of_eq ?_) a1) (le_trans (le_of_eq ?_) a2)
      · congr 1
        simp only [tauC, tr, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
        push_cast; ring
      · congr 1
        simp only [tauC, tr, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
        ring
    have hzero : ∀ w, w ∈ Z ↔ DD μ V n (fun _ => 1) w = 0 ∧ 0 < w.im ∧ w.im < H₀ := fun w => by
      constructor
      · intro hw
        obtain ⟨i1, i2, i3⟩ := Q.inside w hw
        exact ⟨(Q.zeros w ⟨i1.le.trans (by linarith), i2.le, i3.le⟩).mpr hw, i2, i3⟩
      · rintro ⟨hw, i2, i3⟩
        exact (Q.zeros w ⟨hBL w hw, i2.le, i3.le⟩).mp hw
    have hceil : ∀ w : ℂ, w.im = H₀ → DD μ V n (fun _ => 1) w ≠ 0 := fun w hw h0 => by
      have := (Q.zeros w ⟨hBL w h0, by rw [hw]; exact Q.hpos.le, hw.le⟩).mp h0
      exact absurd (Q.inside w this).2.2 (by rw [hw]; exact lt_irrefl _)
    have hconj : ∀ w, DD μ V n (fun _ => 1) (star w) = star (DD μ V n (fun _ => 1) w) :=
      DD_conj n fun _ => 1
    rcases hσ with rfl | rfl
    · refine ⟨H₀, C₁, Z, d, ⟨Q.ne, ?_, ?_, ?_, Q.lower, Q.high, ?_⟩⟩
      · simpa using hzero
      · simpa using hceil
      · intro w hw
        obtain ⟨q, q1, q2, q3⟩ := Q.fac w hw
        have := order_eq q1 q2 q3
        simp only [Complex.ofReal_one, one_mul]
        exact this.symm
      · intro k hk ε hε
        obtain ⟨T₀, hT⟩ := hup k hk ε hε
        refine ⟨T₀, fun s hs hp hi => ?_⟩
        rw [one_mul] at hi
        simpa using hT s hs hp hi
    · have hm : ∀ w : ℂ, ((-1 : ℝ) : ℂ) * w = -w := fun w => by push_cast; ring
      refine ⟨H₀, C₁, Zm Z, fun w => d (-star w), ⟨Q.ne.map, ?_, ?_, ?_, ?_, Q.high, ?_⟩⟩
      · intro w
        rw [mem_Zm, hzero, hm]
        have h1 : DD μ V n (fun _ => 1) (-w) = star (DD μ V n (fun _ => 1) (-star w)) := by
          rw [← hconj]; congr 1; simp
        rw [h1, star_eq_zero]
        simp
      · intro w hw
        rw [hm]
        have h1 : DD μ V n (fun _ => 1) (-w) = star (DD μ V n (fun _ => 1) (-star w)) := by
          rw [← hconj]; congr 1; simp
        rw [h1]
        exact star_ne_zero.mpr (hceil _ (by simpa using hw))
      · intro w hw
        obtain ⟨q, q1, q2, q3⟩ := Q.fac _ (mem_Zm.mp hw)
        have := order_reflect q1 q2 q3 hconj
        simp only [hm]
        rw [star_neg, star_star, neg_neg] at this
        exact this.symm
      · intro t
        have h1 := Amax_Zm Z (-t)
        rw [neg_neg] at h1
        rw [h1]
        refine le_trans (le_of_eq ?_) (Q.lower _)
        rw [norm_starC, norm_neg, Et_eq, Et_eq]; simp
      · intro k hk ε hε
        obtain ⟨T₀, hT⟩ := hup k hk ε hε
        refine ⟨T₀, fun s hs hp hi => ?_⟩
        rw [hm]
        exact lower_half (hT (star s)) (by
          rw [stripI_eq c e1 e2, stripI_eq c e1 e2]; exact JJ_pair_conj c n s) hs hp (by linarith)

/-! ### The index set and the choice of tangent -/

/-- Reversing the tangent `τ` leaves the half-strip integral unchanged, because the cutoff is even:
in the frame `(n, -τ)` the tangential coordinate is `-t` and the path is the reflected one. -/
theorem pathI_reverse {χ : ℝ → ℝ} (hχ : ∀ u, χ (-u) = χ u) (hL : 0 < L) (q : ℂ × ℂ → ℂ)
    (n : ℝ × ℝ) (z t : ℂ) :
    pathI q χ L n z t = ∫ u in Icc (-L) L, cexp (-((u + I * χ u * (-t).im) - -t) ^ 2 / 2) *
      q (fr n z (-(u + I * χ u * (-t).im))) * (1 + I * deriv χ u * (-t).im) := by
  have hd : ∀ u, deriv χ (-u) = -deriv χ u := fun u => by
    have h := deriv_comp_neg χ u
    rw [show (fun x => χ (-x)) = χ from funext hχ] at h
    rw [h, neg_neg]
  have pt : ∀ u : ℝ, cexp (-(((-u : ℝ) + I * χ (-u) * t.im) - t) ^ 2 / 2) *
      q (fr n z ((-u : ℝ) + I * χ (-u) * t.im)) * (1 + I * deriv χ (-u) * t.im) =
      cexp (-((u + I * χ u * (-t).im) - -t) ^ 2 / 2) *
        q (fr n z (-(u + I * χ u * (-t).im))) * (1 + I * deriv χ u * (-t).im) := fun u => by
    have e : ((-u : ℝ) : ℂ) + I * χ (-u) * t.im = -(u + I * χ u * (-t).im) := by
      rw [hχ, neg_im]; push_cast; ring
    have e2 : (1 : ℂ) + I * deriv χ (-u) * t.im = 1 + I * deriv χ u * (-t).im := by
      rw [hd, neg_im]; push_cast; ring
    have e3 : ∀ w : ℂ, -(-w - t) ^ 2 / 2 = -(w - -t) ^ 2 / 2 := fun w => by ring
    rw [e, e2, e3]
  have flip : ∀ f : ℝ → ℂ, ∫ u in Icc (-L) L, f u = ∫ u in Icc (-L) L, f (-u) := fun f => by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_neg, neg_neg]
  unfold pathI
  rw [flip]
  exact integral_congr_ae (Eventually.of_forall pt)

/-- If every point of `V` lies in the cone `|τ·(x - v)| ≤ k n·(v - x)`, then `v` is the only point
of the hull of `V` on the supporting line through `v`. -/
lemma hull_cone {V : Finset (ℝ × ℝ)} {n v : ℝ × ℝ} {k : ℝ} (h1 : IsUnitV n)
    (key : ∀ x ∈ V, |dot (tr n) x - dot (tr n) v| ≤ k * (dot n v - dot n x)) {p : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ (V : Set (ℝ × ℝ))) (hpv : dot n p = dot n v) : p = v := by
  have hl : ∀ (σ : ℝ) (x : ℝ × ℝ), dot (k * n.1 + σ * (tr n).1, k * n.2 + σ * (tr n).2) x =
      k * dot n x + σ * dot (tr n) x := fun σ x => by simp only [dot]; ring
  obtain ⟨x, hx, hx1⟩ := dot_le_of_mem_hull hp (k * n.1 + 1 * (tr n).1, k * n.2 + 1 * (tr n).2)
  obtain ⟨y, hy, hy1⟩ := dot_le_of_mem_hull hp (k * n.1 + -1 * (tr n).1, k * n.2 + -1 * (tr n).2)
  rw [hl, hl, hpv] at hx1 hy1
  have a1 := (abs_le.mp (key x hx)).2
  have a2 := (abs_le.mp (key y hy)).1
  have ht : dot (tr n) p = dot (tr n) v := le_antisymm (by linarith) (by linarith)
  obtain ⟨c1, c2⟩ := coord_lin h1 p
  obtain ⟨d1, d2⟩ := coord_lin h1 v
  exact Prod.ext (by rw [c1, d1, hpv, ht]) (by rw [c2, d2, hpv, ht])

/-- The index set of the two lemmas is the set of outward unit normals of the edges of the support
hull `P`: the unit vectors `n` whose supporting line meets `P` in more than one point. -/
theorem mem_edges_iff {μ : Measure (ℝ × ℝ)} (h : PolygonSupport μ) (n : ℝ × ℝ) :
    n ∈ edges h.finite.toFinset ↔ IsUnitV n ∧ ∃ a ∈ convexHull ℝ μ.support,
      ∃ b ∈ convexHull ℝ μ.support, a ≠ b ∧ dot n a = dot n b ∧
        ∀ x ∈ convexHull ℝ μ.support, dot n x ≤ dot n a := by
  classical
  set V := h.finite.toFinset with hV
  have hP := h.hull_eq
  rw [← hV] at hP
  have hsub : ∀ v ∈ V, v ∈ convexHull ℝ μ.support := fun v hv => by
    rw [hP]; exact subset_convexHull ℝ _ hv
  constructor
  · intro hn
    obtain ⟨h1, v, hv, v', hv', hne, e1, e2⟩ := edge_two hn
    refine ⟨h1, v, hsub v hv, v', hsub v' hv', hne, e1.trans e2.symm, fun x hx => ?_⟩
    rw [hP] at hx
    obtain ⟨w, hw, hle⟩ := dot_le_of_mem_hull hx n
    exact hle.trans ((le_hh hw).trans e1.ge)
  · rintro ⟨h1, a, ha, b, hb, hab, e, hm⟩
    rw [hP] at ha hb
    obtain ⟨v, hv, hva⟩ := dot_le_of_mem_hull ha n
    have hv1 : dot n v = dot n a := le_antisymm (hm v (hsub v hv)) hva
    by_cases hcase : ∃ v' ∈ V, v ≠ v' ∧ dot n v' = dot n v
    · obtain ⟨v', hv', hne, e'⟩ := hcase
      exact mem_edges.mpr ⟨h1, v, hv, v', hv', hne, e'.symm, fun x hx => by
        rw [hv1]; exact hm x (hsub x hx)⟩
    · exfalso
      push Not at hcase
      have hlt : ∀ x ∈ V.erase v, 0 < dot n v - dot n x := fun x hx => by
        have h2 := hcase x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm
        have h3 := hm x (hsub x (Finset.mem_of_mem_erase hx))
        rw [← hv1] at h3
        exact sub_pos.mpr (lt_of_le_of_ne h3 h2)
      obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ x ∈ V.erase v,
          |dot (tr n) x - dot (tr n) v| / (dot n v - dot n x) ≤ k := by
        obtain ⟨k, -, hk⟩ := finite_bound (V.erase v)
          fun x => |dot (tr n) x - dot (tr n) v| / (dot n v - dot n x)
        exact ⟨k, hk⟩
      have key : ∀ x ∈ V, |dot (tr n) x - dot (tr n) v| ≤ k * (dot n v - dot n x) := fun x hx => by
        by_cases hxv : x = v
        · rw [hxv]; simp
        · have hx' := Finset.mem_erase.mpr ⟨hxv, hx⟩
          exact (div_le_iff₀ (hlt x hx')).mp (hk x hx')
      exact hab ((hull_cone h1 key ha hv1.symm).trans
        (hull_cone h1 key hb (e.symm.trans hv1.symm)).symm)

/-- **Lemma 1.** -/
theorem strip_decomposition (h : PolygonSupport μ) : ∃ (χ : ℝ → ℝ) (L r₁ C : ℝ),
    StripDecomposition μ (edges h.finite.toFinset) χ L r₁ C := by
  obtain ⟨χ, L, r₁, C, h1, -⟩ := strip_and_poles h
  exact ⟨χ, L, r₁, C, h1⟩

end InfoTheory.PaperProofs.PolygonalGaussianSupport
