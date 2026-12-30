import InfoTheory.PaperProofs.PoissonIsiHighPeakConstantSupport.PerronShape
import Mathlib.Order.SuccPred.IntervalSucc

/-! The normalizing sum of the output weights is an integral of the Perron eigenfunction, up to
explicit edge terms. -/

noncomputable section
namespace InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
open MeasureTheory Set
open scoped ENNReal NNReal

/-- The normalized input that explains the output level `v` when the previous input is `s`. -/
def xi (l0 p0 p1 A s v : ℝ) : ℝ := (v - (l0 + p1 * (A * s))) / (p0 * A)

variable {p0 p1 r l0 A : ℝ} {psi : ℝ → ℝ}

lemma sqrt_inv_lintegral {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : b - a ≤ d) :
    ∫⁻ v in Ioc a b, ENNReal.ofReal (Real.sqrt v)⁻¹ ≤ ENNReal.ofReal (2 * Real.sqrt d) := by
  obtain ⟨hi, he⟩ := ker_integral (a := 1) (s := 0) one_pos hab (by simpa using ha)
  simp only [one_mul, add_zero, div_one] at hi he
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi)
    (Filter.Eventually.of_forall fun v => by positivity),
    ← intervalIntegral.integral_of_le hab, he]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have h1 := Real.sqrt_nonneg a
  have h2 := Real.sqrt_nonneg d
  have hd0 : 0 ≤ d := by linarith
  have : Real.sqrt b ≤ Real.sqrt a + Real.sqrt d := by
    rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hd0]
    nlinarith [mul_nonneg h1 h2]
  linarith

/-- The middle piece is exactly the eigenvalue equation. -/
lemma mid_lintegral (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) (hl : 0 ≤ l0)
    (hA : 0 < A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫⁻ v in Ioc (l0 + p1 * (A * s)) (l0 + p1 * (A * s) + p0 * A),
      ENNReal.ofReal ((Real.sqrt v)⁻¹ * psi (clip (xi l0 p0 p1 A s v))) ≤
      ENNReal.ofReal (p0 * Real.sqrt A * (r * psi s)) := by
  set b := l0 + p1 * (A * s) with hb
  have hb0 : 0 ≤ b := by have := hs.1; positivity
  have hpA : 0 < p0 * A := by positivity
  have hle : b ≤ b + p0 * A := by linarith
  obtain ⟨B, hB⟩ := h.bdd
  obtain ⟨hi, -⟩ := ker_integral (a := 1) (s := 0) one_pos hle (by simpa using hb0)
  simp only [one_mul, add_zero] at hi
  have hm : Measurable fun v => psi (clip (xi l0 p0 p1 A s v)) := by
    have := h.cont; have := continuous_clip
    unfold xi; fun_prop
  have hint : IntegrableOn (fun v => (Real.sqrt v)⁻¹ * psi (clip (xi l0 p0 p1 A s v)))
      (Ioc b (b + p0 * A)) :=
    Integrable.mul_bdd (c := B) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hi)
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun v => hB _ (clip_mem _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun v => by
    have := h.pos (clip (xi l0 p0 p1 A s v)); positivity), ← intervalIntegral.integral_of_le hle]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsub := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1)
    (fun v => (Real.sqrt v)⁻¹ * psi (clip (xi l0 p0 p1 A s v))) hpA.ne' b
  rw [mul_zero, zero_add, mul_one, add_comm (p0 * A) b, smul_eq_mul] at hsub
  have hsub' : ∫ v in b..b + p0 * A, (Real.sqrt v)⁻¹ * psi (clip (xi l0 p0 p1 A s v)) =
      p0 * A * ∫ x in (0 : ℝ)..1, (Real.sqrt (p0 * A * x + b))⁻¹ *
        psi (clip (xi l0 p0 p1 A s (p0 * A * x + b))) := by
    rw [hsub]; field_simp
  have hsA := Real.sqrt_pos.mpr hA
  have hpt : ∀ x ∈ Ioo (0 : ℝ) 1, (Real.sqrt (p0 * A * x + b))⁻¹ *
      psi (clip (xi l0 p0 p1 A s (p0 * A * x + b))) ≤
      (Real.sqrt A)⁻¹ * ((Real.sqrt (p0 * x + p1 * s))⁻¹ * psi x) := by
    intro x hx
    have hx0 := hx.1
    have e : xi l0 p0 p1 A s (p0 * A * x + b) = x := by unfold xi; rw [← hb]; field_simp; ring
    rw [e, clip_of_mem ⟨hx.1.le, hx.2.le⟩, ← mul_assoc, ← mul_inv, ← Real.sqrt_mul hA.le]
    have hS : 0 < p0 * x + p1 * s := by nlinarith [mul_pos h0 hx0, mul_nonneg h1 hs.1]
    refine mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt ?_)) (h.pos x).le
    rw [hb]; nlinarith
  have hk := (ker_mul_integrable h0 h1 hs.1 h.cont.measurable hB).const_mul (Real.sqrt A)⁻¹
  have hL : IntervalIntegrable (fun x => (Real.sqrt (p0 * A * x + b))⁻¹ *
      psi (clip (xi l0 p0 p1 A s (p0 * A * x + b)))) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mul_bdd (c := B) ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      zero_le_one).mp (ker_integral (a := p0 * A) (s := b) hpA zero_le_one (by simpa using hb0)).1)
      (hm.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => hB _ (clip_mem _))
  have h3 := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hL hk hpt
  rw [intervalIntegral.integral_const_mul] at h3
  have h4 := h.eig s hs
  unfold Kop at h4
  rw [h4] at h3
  rw [hsub']
  refine (mul_le_mul_of_nonneg_left h3 hpA.le).trans (le_of_eq ?_)
  have h5 : A * (Real.sqrt A)⁻¹ = Real.sqrt A :=
    (mul_inv_eq_iff_eq_mul₀ hsA.ne').mpr (Real.mul_self_sqrt hA.le).symm
  calc p0 * A * ((Real.sqrt A)⁻¹ * (r * psi s)) =
        p0 * (A * (Real.sqrt A)⁻¹) * (r * psi s) := by ring
    _ = _ := by rw [h5]

/-- **The normalizer.** The sum of the weights over the counts in the window. -/
theorem normalizer (h : PerronPair p0 p1 r psi) (h0 : 0 < p0) (h1 : 0 ≤ p1) (hl : 0 ≤ l0)
    (hA : 0 < A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {d : ℝ} (hd : 0 ≤ d) (hd1 : 1 ≤ d) (c : ℝ)
    (hc : c = 4 * Real.sqrt (2 * d)) :
    ∑' y : ℕ, ENNReal.ofReal (if l0 + p1 * (A * s) - d ≤ (y : ℝ) + 1 ∧
        (y : ℝ) + 1 ≤ l0 + p1 * (A * s) + p0 * A + d then
      (Real.sqrt ((y : ℝ) + 1))⁻¹ * psi (clip (xi l0 p0 p1 A s ((y : ℝ) + 1))) else 0) ≤
      ENNReal.ofReal (p0 * Real.sqrt A * (r * psi s) + c * psi 0) := by
  set b := l0 + p1 * (A * s) with hb
  have hb0 : 0 ≤ b := by have := hs.1; positivity
  have hpA : 0 < p0 * A := by positivity
  set F : ℝ → ℝ≥0∞ := fun v =>
    ENNReal.ofReal ((Real.sqrt v)⁻¹ * psi (clip (xi l0 p0 p1 A s v))) with hF
  have hFm : Measurable F := by
    have := h.cont; have := continuous_clip
    simp only [hF]; unfold xi; fun_prop
  set S1 := Ioc (max 0 (b - 2 * d)) b
  set S2 := Ioc b (b + p0 * A)
  set S3 := Ioc (b + p0 * A) (b + p0 * A + 2 * d)
  set S := S1 ∪ (S2 ∪ S3)
  have hbound : ∀ v : ℝ, psi (clip (xi l0 p0 p1 A s v)) ≤ psi 0 := fun v =>
    h.le_zero h0 h1 (clip_mem _)
  have hp0 := h.pos 0
  -- each term is an integral over the unit interval ending at `y + 1`
  have hterm : ∀ y : ℕ, ENNReal.ofReal (if b - d ≤ (y : ℝ) + 1 ∧ (y : ℝ) + 1 ≤ b + p0 * A + d then
      (Real.sqrt ((y : ℝ) + 1))⁻¹ * psi (clip (xi l0 p0 p1 A s ((y : ℝ) + 1))) else 0) ≤
      ∫⁻ v in Ioc ((y : ℕ) : ℝ) ((Order.succ y : ℕ) : ℝ), S.indicator F v := by
    intro y
    have hsucc : ((Order.succ y : ℕ) : ℝ) = (y : ℝ) + 1 := by simp
    rw [hsucc]
    split_ifs with hy
    · have hvol : volume (Ioc (y : ℝ) ((y : ℝ) + 1)) = 1 := by simp
      have hconst : ∫⁻ _ in Ioc (y : ℝ) ((y : ℝ) + 1), ENNReal.ofReal
          ((Real.sqrt ((y : ℝ) + 1))⁻¹ * psi (clip (xi l0 p0 p1 A s ((y : ℝ) + 1)))) =
          ENNReal.ofReal ((Real.sqrt ((y : ℝ) + 1))⁻¹ *
            psi (clip (xi l0 p0 p1 A s ((y : ℝ) + 1)))) := by
        rw [setLIntegral_const, hvol, mul_one]
      rw [← hconst]
      refine setLIntegral_mono' measurableSet_Ioc fun v hv => ?_
      have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
      have hv0 : 0 < v := hy0.trans_lt hv.1
      have hvS : v ∈ S := by
        rcases le_or_gt v b with h2 | h2
        · exact Or.inl ⟨max_lt hv0 (by linarith [hv.1, hy.1]), h2⟩
        · rcases le_or_gt v (b + p0 * A) with h3 | h3
          · exact Or.inr (Or.inl ⟨h2, h3⟩)
          · exact Or.inr (Or.inr ⟨h3, by linarith [hv.2, hy.2]⟩)
      rw [indicator_of_mem hvS]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx : xi l0 p0 p1 A s v ≤ xi l0 p0 p1 A s ((y : ℝ) + 1) := by
        unfold xi; gcongr; exact hv.2
      have hclip : clip (xi l0 p0 p1 A s v) ≤ clip (xi l0 p0 p1 A s ((y : ℝ) + 1)) := by
        unfold clip; gcongr
      have := h.pos (clip (xi l0 p0 p1 A s ((y : ℝ) + 1)))
      exact mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr hv0) (Real.sqrt_le_sqrt hv.2))
        (h.anti h0 h1 (clip_mem _) (clip_mem _) hclip) this.le (by positivity)
    · simp
  have hedge : ∀ a b' : ℝ, 0 ≤ a → a ≤ b' → b' - a ≤ 2 * d →
      ∫⁻ v in Ioc a b', F v ≤ ENNReal.ofReal (2 * Real.sqrt (2 * d) * psi 0) := by
    intro a b' ha hab hd'
    calc _ ≤ ∫⁻ v in Ioc a b', ENNReal.ofReal (Real.sqrt v)⁻¹ * ENNReal.ofReal (psi 0) := by
          refine lintegral_mono fun v => ?_
          simp only [hF]
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hbound v) (by positivity))
      _ ≤ _ := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact sqrt_inv_lintegral ha hab hd'
  have hmono : Monotone fun y : ℕ => (y : ℝ) := Nat.mono_cast
  calc _ ≤ ∑' y : ℕ, ∫⁻ v in Ioc ((y : ℕ) : ℝ) ((Order.succ y : ℕ) : ℝ), S.indicator F v :=
        ENNReal.tsum_le_tsum hterm
    _ = ∫⁻ v in ⋃ y : ℕ, Ioc ((y : ℕ) : ℝ) ((Order.succ y : ℕ) : ℝ), S.indicator F v :=
        (lintegral_iUnion (fun _ => measurableSet_Ioc) hmono.pairwise_disjoint_on_Ioc_succ _).symm
    _ ≤ ∫⁻ v, S.indicator F v := setLIntegral_le_lintegral _ _
    _ = ∫⁻ v in S, F v := lintegral_indicator
        (measurableSet_Ioc.union (measurableSet_Ioc.union measurableSet_Ioc)) _
    _ ≤ (∫⁻ v in S1, F v) + ((∫⁻ v in S2, F v) + ∫⁻ v in S3, F v) :=
        (lintegral_union_le _ _ _).trans (by gcongr; exact lintegral_union_le _ _ _)
    _ ≤ ENNReal.ofReal (2 * Real.sqrt (2 * d) * psi 0) +
        (ENNReal.ofReal (p0 * Real.sqrt A * (r * psi s)) +
          ENNReal.ofReal (2 * Real.sqrt (2 * d) * psi 0)) := by
        gcongr
        · refine hedge _ _ (le_max_left _ _) (max_le hb0 (by linarith)) ?_
          linarith [le_max_right 0 (b - 2 * d)]
        · exact mid_lintegral h h0 h1 hl hA hs
        · exact hedge _ _ (by positivity) (by linarith) (by linarith)
    _ = _ := by
        have := h.pos s; have := h.r_pos
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), hc]
        congr 1; ring

end InfoTheory.PaperProofs.PoissonIsiHighPeakConstant
