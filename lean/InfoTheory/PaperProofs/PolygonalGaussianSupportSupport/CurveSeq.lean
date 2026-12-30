import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.CurveMax
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.EdgeFrame

/-!
# Limit directions: bounded and tied configurations

`StripData G` records the output of Lemmas 1 and 2 for a map `G`.  It is instantiated for the
averaged posterior mean in `StripInstance`.
-/

open Filter Topology Metric Set Complex

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- The conclusions of the contour decomposition and of the residue expansion. -/
structure StripData (G : ℂ × ℂ → ℂ × ℂ) where
  N : Finset (ℝ × ℝ)
  ne : N.Nonempty
  unit : ∀ n ∈ N, IsUnitV n
  J : ℝ × ℝ → ℂ × ℂ → ℂ × ℂ
  K : ℝ
  hK : 0 ≤ K
  dec : ∀ s, ‖G s - ∑ n ∈ N, J n s‖ ≤ K + K * (1 + ‖s‖) ^ 2 * Real.exp (E0 s + K * ‖s‖)
  rough : ∀ n ∈ N, ∀ s, ‖J n s‖ ≤
    K * (1 + ‖tn n s‖) * Real.exp (Lexp n s + K * |(tn n s).re|)
  Z : ℝ × ℝ → ℝ → Finset ℂ
  d : ℝ × ℝ → ℝ → ℂ → ℕ
  Zne : ∀ n ∈ N, ∀ σ, (σ = 1 ∨ σ = -1) → (Z n σ).Nonempty
  dpos : ∀ n ∈ N, ∀ σ, (σ = 1 ∨ σ = -1) → ∀ w ∈ Z n σ, 0 < d n σ w
  poles : ∀ n ∈ N, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ c > 0, ∀ ε > 0, ∃ T₀ : ℝ, ∀ s,
    T₀ ≤ ‖tn n s‖ → c * ‖s‖ ≤ (pn n s).re → ‖tn n s‖ / 2 ≤ σ * (tn n s).im →
    ‖J n s - (I * (√(2 * Real.pi) : ℝ) * σ * Bsum (Z n σ) (d n σ) (σ * tn n s)) • tauC n‖ ≤
      ε * Amax (Z n σ) (σ * tn n s)

variable {G : ℂ × ℂ → ℂ × ℂ}

/-- All terms outside `W` are controlled by a common exponent. -/
lemma StripData.others (S : StripData G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ W ⊆ S.N, ∀ (s : ℂ × ℂ) (M : ℝ),
    E0 s ≤ M → (∀ n ∈ S.N \ W, Lexp n s ≤ M) →
    ‖G s - ∑ n ∈ W, S.J n s‖ ≤ C + C * Real.exp (M + C * ‖s‖) := by
  classical
  have hK := S.hK
  refine ⟨S.K * (1 + S.N.card) + 2 * S.K + 2, by positivity, fun W hW s M h0 hM => ?_⟩
  set x := ‖s‖
  have hx : 0 ≤ x := norm_nonneg s
  set C := S.K * (1 + S.N.card) + 2 * S.K + 2 with hC
  have h1 : ∀ y : ℝ, 0 ≤ y → 1 + y ≤ Real.exp y := fun y _ => by
    linarith [Real.add_one_le_exp y]
  have e1 : ‖G s - ∑ n ∈ S.N, S.J n s‖ ≤ S.K + S.K * Real.exp (M + (2 * S.K + 2) * x) := by
    refine (S.dec s).trans ?_
    have : (1 + x) ^ 2 * Real.exp (E0 s + S.K * x) ≤ Real.exp (M + (2 * S.K + 2) * x) := by
      calc _ ≤ (Real.exp x) ^ 2 * Real.exp (M + S.K * x) := by
            gcongr; exact h1 x hx
        _ = Real.exp (M + (S.K + 2) * x) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hK hx])
    have := mul_le_mul_of_nonneg_left this hK
    linarith
  have e2 : ‖∑ n ∈ S.N \ W, S.J n s‖ ≤ S.N.card * (S.K * Real.exp (M + (2 * S.K + 2) * x)) := by
    calc _ ≤ ∑ n ∈ S.N \ W, S.K * Real.exp (M + (2 * S.K + 2) * x) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
          have hnN := (Finset.mem_sdiff.mp hn).1
          have ht := norm_tn_le (S.unit n hnN) s
          have ht2 := Complex.abs_re_le_norm (tn n s)
          refine (S.rough n hnN s).trans ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hK
          calc _ ≤ Real.exp (2 * x) * Real.exp (M + S.K * (2 * x)) := by
                gcongr
                · exact (by linarith : 1 + ‖tn n s‖ ≤ 1 + 2 * x).trans (h1 _ (by positivity))
                · exact hM n hn
                · exact ht2.trans ht
            _ = _ := by rw [← Real.exp_add]; congr 1; ring
      _ = (S.N \ W).card * (S.K * Real.exp (M + (2 * S.K + 2) * x)) := by simp
      _ ≤ _ := by
          gcongr; exact Finset.sdiff_subset
  have e3 : G s - ∑ n ∈ W, S.J n s = (G s - ∑ n ∈ S.N, S.J n s) + ∑ n ∈ S.N \ W, S.J n s := by
    rw [← Finset.sum_sdiff hW]; abel
  have e4 : Real.exp (M + (2 * S.K + 2) * x) ≤ Real.exp (M + C * x) := by
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ S.K * (1 + S.N.card) * x := by positivity
    rw [hC]; nlinarith
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  have hp := Real.exp_pos (M + C * x)
  have h5 : S.K ≤ C := by
    rw [hC]; nlinarith [mul_nonneg hK (Nat.cast_nonneg (α := ℝ) S.N.card)]
  have h6 : S.K * (1 + S.N.card) ≤ C := by rw [hC]; linarith
  calc _ ≤ S.K + (S.K * (1 + S.N.card)) * Real.exp (M + (2 * S.K + 2) * x) := by linarith
    _ ≤ C + C * Real.exp (M + C * x) := by gcongr

/-! ### Elementary growth comparisons -/

lemma quad_dom {a : ℝ} (ha : 0 < a) (C : ℝ) : ∀ᶠ r : ℝ in atTop, C * r + C ≤ a * r ^ 2 := by
  filter_upwards [eventually_ge_atTop (max 1 (2 * |C| / a))] with r hr
  have h1 : 1 ≤ r := (le_max_left _ _).trans hr
  have h2 : 2 * |C| ≤ a * r := by
    have := (le_max_right _ _).trans hr; rw [div_le_iff₀ ha] at this; linarith
  nlinarith [le_abs_self C, abs_nonneg C, mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ r)]

/-- A lower-order term is negligible against a larger quadratic exponential. -/
lemma growth {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {C : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, C + C * r + C * Real.exp (a * r ^ 2 + C * r + C) ≤
      ε * Real.exp (b * r ^ 2 - C * r - C) := by
  have h1 := quad_dom (sub_pos.mpr hab) (2 * C + 1 + |Real.log (2 * C + 1)| + |Real.log ε|)
  filter_upwards [h1, eventually_ge_atTop 0] with r hr hr0
  have hr0 : 0 ≤ r := hr0
  set D := 2 * C + 1 + |Real.log (2 * C + 1)| + |Real.log ε| with hD
  have hex : 1 + r ≤ Real.exp (a * r ^ 2 + (C + 1) * r + C) := by
    have := Real.add_one_le_exp r
    refine (by linarith : 1 + r ≤ Real.exp r).trans (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_nonneg hC hr0, mul_nonneg ha (sq_nonneg r)]
  have h2 : C + C * r + C * Real.exp (a * r ^ 2 + C * r + C) ≤
      (2 * C + 1) * Real.exp (a * r ^ 2 + (C + 1) * r + C) := by
    have : Real.exp (a * r ^ 2 + C * r + C) ≤ Real.exp (a * r ^ 2 + (C + 1) * r + C) :=
      Real.exp_le_exp.mpr (by linarith)
    nlinarith [Real.exp_pos (a * r ^ 2 + (C + 1) * r + C)]
  refine h2.trans ?_
  rw [← Real.exp_log (show 0 < 2 * C + 1 by positivity)]
  conv_rhs => rw [← Real.exp_log hε]
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have l1 := le_abs_self (Real.log (2 * C + 1))
  have l2 := neg_abs_le (Real.log ε)
  have h3 : 0 ≤ |Real.log (2 * C + 1)| := abs_nonneg _
  have h4 : 0 ≤ |Real.log ε| := abs_nonneg _
  have h5 : (2 * C + 1) * r + (2 * C + 1) + |Real.log (2 * C + 1)| + |Real.log ε| ≤
      (b - a) * r ^ 2 := by
    refine le_trans ?_ hr
    rw [hD]; nlinarith [mul_nonneg h3 hr0, mul_nonneg h4 hr0]
  nlinarith

/-! ### Sequences realizing a limit direction -/

/-- A sequence in `X` realizing the direction `z`. -/
structure Realizes (X : Set (ℂ × ℂ)) (z : ℂ × ℂ) (s : ℕ → ℂ × ℂ) (r : ℕ → ℝ) : Prop where
  mem : ∀ l, s l ∈ X
  pos : ∀ l, 0 < r l
  top : Tendsto r atTop atTop
  lim : Tendsto (fun l => (r l)⁻¹ • s l) atTop (𝓝 z)

lemma Realizes.comp {X z s r} (h : Realizes X z s r) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    Realizes X z (s ∘ ψ) (r ∘ ψ) :=
  ⟨fun _ => h.mem _, fun _ => h.pos _, h.top.comp hψ.tendsto_atTop, h.lim.comp hψ.tendsto_atTop⟩

lemma Realizes.gt {X z s r} (h : Realizes X z s r) {H : ℂ × ℂ → ℝ} (hc : Continuous H)
    {m : ℝ} (hm : m < H z) : ∀ᶠ l in atTop, m < H ((r l)⁻¹ • s l) :=
  ((hc.tendsto z).comp h.lim).eventually (lt_mem_nhds hm)

lemma Realizes.lt {X z s r} (h : Realizes X z s r) {H : ℂ × ℂ → ℝ} (hc : Continuous H)
    {m : ℝ} (hm : H z < m) : ∀ᶠ l in atTop, H ((r l)⁻¹ • s l) < m :=
  ((hc.tendsto z).comp h.lim).eventually (gt_mem_nhds hm)

lemma Realizes.eq {X z s r} (h : Realizes X z s r) (l : ℕ) : s l = r l • ((r l)⁻¹ • s l) := by
  rw [smul_inv_smul₀ (h.pos l).ne']

lemma Realizes.norm_le {X z s r} (h : Realizes X z s r) :
    ∀ᶠ l in atTop, ‖s l‖ ≤ (‖z‖ + 1) * r l := by
  filter_upwards [h.lt continuous_norm (lt_add_one ‖z‖)] with l hl
  rw [h.eq l, norm_smul, Real.norm_of_nonneg (h.pos l).le, mul_comm]
  exact mul_le_mul_of_nonneg_right hl.le (h.pos l).le

lemma Realizes.tendsto_norm {X z s r} (h : Realizes X z s r) (hz : z ≠ 0) :
    Tendsto (fun l => ‖s l‖) atTop atTop := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 := h.top.atTop_mul_const (half_pos hz')
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [h.gt continuous_norm (half_lt_self hz')] with l hl
  conv_rhs => rw [h.eq l, norm_smul, Real.norm_of_nonneg (h.pos l).le]
  exact mul_le_mul_of_nonneg_left hl.le (h.pos l).le

lemma Realizes.E0_le {X z s r} (h : Realizes X z s r) {m : ℝ} (hm : E0 z < m) :
    ∀ᶠ l in atTop, E0 (s l) ≤ m * r l ^ 2 := by
  filter_upwards [h.lt continuous_E0 hm] with l hl
  rw [h.eq l, E0_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right hl.le (sq_nonneg _)

lemma Realizes.Lexp_le {X z s r} (h : Realizes X z s r) {n} {m : ℝ} (hm : Lexp n z < m) :
    ∀ᶠ l in atTop, Lexp n (s l) ≤ m * r l ^ 2 := by
  filter_upwards [h.lt (continuous_Lexp n) hm] with l hl
  rw [h.eq l, Lexp_smul _ (h.pos l).le, mul_comm]
  exact mul_le_mul_of_nonneg_right hl.le (sq_nonneg _)

lemma limDir_realizes {X z} (hz : z ∈ LimDir X) : z ≠ 0 ∧ ∃ s r, Realizes X z s r := by
  obtain ⟨h0, s, r, h1, h2, h3, h4⟩ := hz
  exact ⟨h0, s, r, h1, h2, h3, h4⟩

/-- If every exponent is negative, `G` stays bounded, which is impossible on fixed points. -/
theorem not_all_neg (S : StripData G) {z : ℂ × ℂ} (hz : z ∈ LimDir (Nonisol G))
    (hQ : 0 < (Qc z).re) (hneg : ∀ n ∈ S.N, Lexp n z < 0) : False := by
  obtain ⟨hz0, s, r, h⟩ := limDir_realizes hz
  obtain ⟨C, hC, hb⟩ := S.others
  obtain ⟨m, hm0, hm⟩ : ∃ m < 0, E0 z < m ∧ ∀ n ∈ S.N, Lexp n z < m := by
    set M := S.N.sup' S.ne (fun n => Lexp n z)
    have hM : M < 0 := (Finset.sup'_lt_iff _).mpr hneg
    have hE : E0 z < 0 := by unfold E0; linarith
    refine ⟨max M (E0 z) / 2, by linarith [max_lt hM hE], ?_, fun n hn => ?_⟩
    · have := le_max_right M (E0 z); linarith [max_lt hM hE]
    · have h1 : Lexp n z ≤ M := Finset.le_sup' (fun n => Lexp n z) hn
      have := le_max_left M (E0 z); linarith [max_lt hM hE]
  have hall : ∀ᶠ l in atTop, ∀ n ∈ S.N, Lexp n (s l) ≤ m * r l ^ 2 := by
    rw [Filter.eventually_all_finset]; exact fun n hn => h.Lexp_le (hm.2 n hn)
  have hq := h.top.eventually (quad_dom (neg_pos.mpr hm0) (C * (‖z‖ + 1)))
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := (hall.and ((h.E0_le hm.1).and (h.norm_le.and
    (hq.and ((h.tendsto_norm hz0).eventually_gt_atTop (C + C)))))).exists
  have h6 := hb ∅ (by simp) (s l) _ h2 (by simpa using h1)
  rw [Finset.sum_empty, sub_zero, (h.mem l).1] at h6
  have h7 : Real.exp (m * r l ^ 2 + C * ‖s l‖) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ C * (‖z‖ + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 hC]
  nlinarith [mul_le_mul_of_nonneg_left h7 hC]

/-- `√(2π) ≥ 1`. -/
lemma one_le_sqrt_two_pi : 1 ≤ √(2 * Real.pi) := by
  rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]

/-- **Slope tie.**  If the maximal positive exponent is attained exactly on `W`, whose tangents are
independent, then in one frame of `W` two distinct pole slopes tie. -/
theorem slope_tie (S : StripData G) {z : ℂ × ℂ} (hz : z ∈ LimDir (Nonisol G))
    (hQ : 0 ≤ (Qc z).re) {m₀ : ℝ} (hm₀ : 0 < m₀) {W : Finset (ℝ × ℝ)} (hWN : W ⊆ S.N)
    (hWne : W.Nonempty) (hW : ∀ n ∈ W, m₀ < Lexp n z ∧ 0 < (pn n z).re)
    (hother : ∀ n ∈ S.N \ W, Lexp n z < m₀) {κ : ℝ} (hκ : 0 < κ)
    (hind : ∀ c : ℝ × ℝ → ℂ, ∀ n ∈ W, ‖c n‖ ≤ κ * ‖∑ m ∈ W, c m • tauC m‖) :
    ∃ n ∈ W, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ w ∈ S.Z n σ, ∃ w' ∈ S.Z n σ, w ≠ w' ∧
      ((w - w') * (σ * tn n z)).re = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hz0, s, r, h⟩ := limDir_realizes hz
  obtain ⟨C, hC, hb⟩ := S.others
  -- orientation
  let σ : ℝ × ℝ → ℝ := fun n => if 0 < (tn n z).im then 1 else -1
  have hσ : ∀ n, σ n = 1 ∨ σ n = -1 := fun n => by
    by_cases hh : 0 < (tn n z).im <;> simp [σ, hh]
  have hσs : ∀ n, ((σ n : ℝ) : ℂ) ^ 2 = 1 := fun n => by rcases hσ n with e | e <;> simp [e]
  have hEσ : ∀ n t, Et (σ n * t) = Et t := fun n t => by rcases hσ n with e | e <;> simp [e, Et_neg]
  have hnσ : ∀ n (t : ℂ), ‖(σ n : ℂ) * t‖ = ‖t‖ := fun n t => by
    rcases hσ n with e | e <;> simp [e]
  have hT : ∀ n ∈ W, 0 < ‖tn n z‖ ∧ ‖tn n z‖ / 2 < σ n * (tn n z).im := by
    intro n hn
    have h1 := (hW n hn).1.trans_le (Lexp_le_Et n z)
    rw [Et_eq] at h1
    have h2 : 0 < (tn n z).im ^ 2 := by nlinarith [sq_nonneg (tn n z).re]
    have him : (tn n z).im ≠ 0 := by intro h0; simp [h0] at h2
    have h3 : σ n * (tn n z).im = |(tn n z).im| := by
      by_cases hh : 0 < (tn n z).im
      · simp [σ, hh, abs_of_pos hh]
      · simp [σ, hh, abs_of_nonpos (not_lt.mp hh)]
    have h4 : ‖tn n z‖ ^ 2 = (tn n z).re ^ 2 + (tn n z).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h5 : 0 < |(tn n z).im| := abs_pos.mpr him
    refine ⟨norm_pos_iff.mpr fun h0 => him (by rw [h0]; rfl), ?_⟩
    rw [h3]
    refine lt_of_pow_lt_pow_left₀ 2 h5.le ?_
    rw [div_pow, h4, sq_abs]; nlinarith
  -- constants
  have hC1 : ∀ n ∈ W, ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ t, Real.exp (Et t - C₁ * (1 + ‖t‖)) ≤
      Amax (S.Z n (σ n)) t := fun n hn => Amax_lower (S.Zne n (hWN hn) _ (hσ n))
  choose! C₁ hC₁0 hC₁ using hC1
  set D := ∑ n ∈ W, C₁ n
  have hD : ∀ n ∈ W, C₁ n ≤ D := fun n hn => Finset.single_le_sum hC₁0 hn
  have hD0 : 0 ≤ D := Finset.sum_nonneg hC₁0
  set R := ‖z‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨m₁, hm₁, hm₁'⟩ : ∃ m₁, m₀ < m₁ ∧ ∀ n ∈ W, m₁ < Lexp n z := by
    set M := W.inf' hWne (fun n => Lexp n z)
    have hM : m₀ < M := (Finset.lt_inf'_iff _).mpr fun n hn => (hW n hn).1
    refine ⟨(m₀ + M) / 2, by linarith, fun n hn => ?_⟩
    have : M ≤ Lexp n z := Finset.inf'_le (fun n => Lexp n z) hn
    linarith
  have hcard : (0:ℝ) < W.card := by exact_mod_cast hWne.card_pos
  set ε : ℝ := 1 / (8 * κ * W.card) with hε
  have hε0 : 0 < ε := by positivity
  -- eventual facts
  have a1 : ∀ᶠ l in atTop, ∀ n ∈ S.N \ W, Lexp n (s l) ≤ m₀ * r l ^ 2 := by
    rw [Filter.eventually_all_finset]; exact fun n hn => h.Lexp_le (hother n hn)
  have a2 := h.E0_le (show E0 z < m₀ by unfold E0; linarith)
  have a3 : ∀ᶠ l in atTop, ∀ n ∈ W, m₁ * r l ^ 2 ≤ Et (tn n (s l)) := by
    rw [Filter.eventually_all_finset]; intro n hn
    filter_upwards [h.gt (continuous_Lexp n) (hm₁' n hn)] with l hl
    refine le_trans ?_ (Lexp_le_Et n (s l))
    conv_rhs => rw [h.eq l, Lexp_smul _ (h.pos l).le, mul_comm]
    exact mul_le_mul_of_nonneg_right hl.le (sq_nonneg _)
  have a4 : ∀ᶠ l in atTop, ∀ n ∈ W, Amax (S.Z n (σ n)) (σ n * tn n (s l)) ≤
      2 * ‖Bsum (S.Z n (σ n)) (S.d n (σ n)) (σ n * tn n (s l))‖ := by
    rw [Filter.eventually_all_finset]; intro n hn
    refine no_tie_lower (S.Zne n (hWN hn) _ (hσ n)) (S.dpos n (hWN hn) _ (hσ n))
      (t := fun l => σ n * tn n (s l)) (r := r) h.pos h.top (T := σ n * tn n z) ?_ ?_
    · have := (((continuous_tn n).tendsto z).comp h.lim).const_mul ((σ n : ℝ) : ℂ)
      refine this.congr fun l => ?_
      simp only [Function.comp, tn_smul, Complex.real_smul]; ring
    · exact fun w hw w' hw' hne => hcon n hn _ (hσ n) w hw w' hw' hne
  have a5 : ∀ᶠ l in atTop, ∀ n ∈ W,
      ‖S.J n (s l) - (I * (√(2 * Real.pi) : ℝ) * σ n * Bsum (S.Z n (σ n)) (S.d n (σ n))
        (σ n * tn n (s l))) • tauC n‖ ≤ ε * Amax (S.Z n (σ n)) (σ n * tn n (s l)) := by
    rw [Filter.eventually_all_finset]; intro n hn
    have hp := (hW n hn).2
    obtain ⟨T₀, hT₀⟩ := S.poles n (hWN hn) (σ n) (hσ n) ((pn n z).re / (2 * R)) (by positivity)
      ε hε0
    have hT' := hT n hn
    have b1 := h.gt (H := fun x => ‖tn n x‖) (continuous_tn n).norm (half_lt_self hT'.1)
    have b2 := h.gt (H := fun x => (pn n x).re) (Complex.continuous_re.comp (continuous_pn n))
      (half_lt_self hp)
    have b3 := h.gt (H := fun x => σ n * (tn n x).im - ‖tn n x‖ / 2)
      ((continuous_const.mul (Complex.continuous_im.comp (continuous_tn n))).sub
        ((continuous_tn n).norm.div_const _)) (sub_pos.mpr hT'.2)
    have b4 := (h.top.atTop_mul_const (half_pos hT'.1)).eventually_ge_atTop T₀
    filter_upwards [b1, b2, b3, b4, h.norm_le] with l c1 c2 c3 c4 c5
    have hr := h.pos l
    have et : tn n (s l) = r l * tn n ((r l)⁻¹ • s l) := by
      conv_lhs => rw [h.eq l, tn_smul]
    have ep : pn n (s l) = r l * pn n ((r l)⁻¹ • s l) := by
      conv_lhs => rw [h.eq l, pn_smul]
    refine hT₀ (s l) ?_ ?_ ?_
    · rw [et, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact c4.trans (mul_le_mul_of_nonneg_left c1.le hr.le)
    · rw [ep, Complex.re_ofReal_mul]
      calc _ ≤ (pn n z).re / (2 * R) * (R * r l) := by gcongr
        _ = r l * ((pn n z).re / 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left c2.le hr.le
    · rw [et, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.im_ofReal_mul]
      nlinarith
  have a6 := h.top.eventually (growth hm₀.le hm₁ (C := C + C * R + R + D + 2 * D * R)
    (by positivity) hε0)
  obtain ⟨l, b1, b2, b3, b4, b5, b6, b7⟩ := (a1.and (a2.and (a3.and (a4.and (a5.and
    (a6.and h.norm_le)))))).exists
  have hr := h.pos l
  set A : ℝ × ℝ → ℝ := fun n => Amax (S.Z n (σ n)) (σ n * tn n (s l))
  set B : ℝ × ℝ → ℂ := fun n => Bsum (S.Z n (σ n)) (S.d n (σ n)) (σ n * tn n (s l))
  have hApos : ∀ n ∈ W, 0 < A n := fun n hn => Amax_pos (S.Zne n (hWN hn) _ (hσ n)) _
  have hsumA : 0 < ∑ n ∈ W, A n := Finset.sum_pos hApos hWne
  set c : ℝ × ℝ → ℂ := fun n => I * (√(2 * Real.pi) : ℝ) * σ n * B n
  have hcn : ∀ n, ‖B n‖ ≤ ‖c n‖ := fun n => by
    simp only [c, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have : ‖σ n‖ = 1 := by rcases hσ n with e | e <;> simp [e]
    rw [this, mul_one]
    nlinarith [one_le_sqrt_two_pi, norm_nonneg (B n)]
  -- the sum of the leading terms is small
  have hsmall : ‖∑ n ∈ W, c n • tauC n‖ ≤ 2 * ε * ∑ n ∈ W, A n := by
    have k1 := hb W hWN (s l) _ b2 b1
    rw [(h.mem l).1] at k1
    have k2 : ‖∑ n ∈ W, (S.J n (s l) - c n • tauC n)‖ ≤ ε * ∑ n ∈ W, A n := by
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum b5)
    have k3 : C + C * Real.exp (m₀ * r l ^ 2 + C * ‖s l‖) + ‖s l‖ ≤ ε * ∑ n ∈ W, A n := by
      obtain ⟨n₀, hn₀⟩ := hWne
      set C' := C + C * R + R + D + 2 * D * R with hC'
      have q1 : 0 ≤ C * R := by positivity
      have q2 : 0 ≤ D * R := by positivity
      have q3 : Real.exp (m₀ * r l ^ 2 + C * ‖s l‖) ≤ Real.exp (m₀ * r l ^ 2 + C' * r l + C') := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left b7 hC
        have q4 : C * R * r l ≤ C' * r l := by
          refine mul_le_mul_of_nonneg_right ?_ hr.le; rw [hC']; linarith
        have : 0 ≤ C' := by positivity
        nlinarith
      have q5 : C ≤ C' := by rw [hC']; linarith
      have q6 : R ≤ C' := by rw [hC']; linarith
      have q7 : C + C * Real.exp (m₀ * r l ^ 2 + C * ‖s l‖) + ‖s l‖ ≤
          C' + C' * r l + C' * Real.exp (m₀ * r l ^ 2 + C' * r l + C') := by
        have e1 : C * Real.exp (m₀ * r l ^ 2 + C * ‖s l‖) ≤
          C' * Real.exp (m₀ * r l ^ 2 + C' * r l + C') := by gcongr
        have e2 : R * r l ≤ C' * r l := by gcongr
        linarith
      refine q7.trans (b6.trans (mul_le_mul_of_nonneg_left ?_ hε0.le))
      refine le_trans ?_ (Finset.single_le_sum (fun n hn => (hApos n hn).le) hn₀)
      refine le_trans (Real.exp_le_exp.mpr ?_) (hC₁ n₀ hn₀ _)
      rw [hEσ, hnσ]
      have g1 := b3 n₀ hn₀
      have g2 := norm_tn_le (S.unit n₀ (hWN hn₀)) (s l)
      have g3 : C₁ n₀ * (1 + ‖tn n₀ (s l)‖) ≤ D * (1 + 2 * (R * r l)) := by
        gcongr
        · exact hD n₀ hn₀
        · linarith
      have g4 : D * (1 + 2 * (R * r l)) ≤ C' * r l + C' := by
        have : 2 * D * R * r l ≤ C' * r l := by
          refine mul_le_mul_of_nonneg_right ?_ hr.le; rw [hC']; linarith
        have : D ≤ C' := by rw [hC']; linarith
        nlinarith
      linarith
    have k4 : ∑ n ∈ W, c n • tauC n = s l - (s l - ∑ n ∈ W, S.J n (s l)) -
        ∑ n ∈ W, (S.J n (s l) - c n • tauC n) := by
      rw [Finset.sum_sub_distrib]; abel
    rw [k4]
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le (s l) (s l - ∑ n ∈ W, S.J n (s l))
    linarith
  have hB : ∀ n ∈ W, ‖B n‖ ≤ κ * (2 * ε * ∑ n ∈ W, A n) := fun n hn =>
    (hcn n).trans ((hind c n hn).trans (mul_le_mul_of_nonneg_left hsmall hκ.le))
  have hfin : ∑ n ∈ W, A n ≤ W.card * (2 * (κ * (2 * ε * ∑ n ∈ W, A n))) := by
    calc _ ≤ ∑ n ∈ W, 2 * (κ * (2 * ε * ∑ n ∈ W, A n)) :=
          Finset.sum_le_sum fun n hn => (b4 n hn).trans (by linarith [hB n hn])
      _ = _ := by simp
  have : W.card * (2 * (κ * (2 * ε * ∑ n ∈ W, A n))) = (∑ n ∈ W, A n) / 2 := by
    rw [hε]; field_simp; ring
  linarith

end InfoTheory.PaperProofs.PolygonalGaussianSupport
