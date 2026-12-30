import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.CovZ
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SmoothRule
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.FiniteExp

/-!
# Local achievability: bounded rules near a boundary point
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ} {α : Type*} [Fintype α] {ℓ : α → Fin k → ℝ} {a : α → ℝ} {Q : DMC (Fin k) α}

lemma EE_eq_integral {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] {q : α → ℝ}
    (h0 : ∀ a, 0 ≤ q a) (n : ℕ) (X : (Fin n → α) → E) (f : E → ℝ) :
    EE q n (fun y => f (X y)) = ∫ x, f x ∂(pushM q n X) := by
  rw [pushM, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (Finset.prod_nonneg fun r _ => h0 _), smul_eq_mul]
  · intro y _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Rescaled efficient statistic on the coordinates `Z`. -/
noncomputable def effX (Q : DMC (Fin k) α) (ℓ : α → Fin k → ℝ) (p : Fin k → ℝ) (Z : Finset (Fin k))
    (n : ℕ) (y : Fin n → α) : EuclideanSpace ℝ Z :=
  ∑ r, toLp 2 fun i : Z => (Real.sqrt n)⁻¹ * effW Q ℓ p i (y r)

lemma infoM_inv_symm (hQ : PatChan ℓ a Q) (hℓ : ∀ y x, 0 < ℓ y x) (hid : Identifying Q)
    (p : ProbDist (Fin k)) (Z : Finset (Fin k)) : (covZ Q p.pmf Z).PosSemidef :=
  (covZ_posDef hℓ hQ hid p Z).posSemidef

/-- Weak limit of the efficient statistic under local alternatives. -/
theorem effX_weak (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {p : ℕ → ProbDist (Fin k)} {p₀ : ProbDist (Fin k)}
    (hp : Tendsto (fun j => (p j).pmf) atTop (𝓝 p₀.pmf)) (Z : Finset (Fin k)) {h : Z → ℝ}
    (hh : ∀ i : Z, Tendsto (fun j => Real.sqrt (N j) * (p j).pmf i) atTop (𝓝 (h i))) :
    Tendsto (fun j => pushP (marg_nonneg' Q (p j)) (marg_sum' Q (p j)) (N j)
      (effX Q ℓ p₀.pmf Z (N j))) atTop (𝓝 (gNP h (covZ Q p₀.pmf Z))) := by
  have hq : ∀ y, Tendsto (fun j => outputMarginal Q (p j).pmf y) atTop
      (𝓝 (outputMarginal Q p₀.pmf y)) := by
    intro y; simp only [hQ.marg]
    exact (((continuous_lp y).tendsto _).comp hp).const_mul _
  refine tendsto_pushM_gaussian hN (fun j => marg_nonneg' Q (p j)) (fun j => marg_sum' Q (p j)) hq
    (c := fun j y => toLp 2 fun i : Z => (Real.sqrt (N j))⁻¹ * effW Q ℓ p₀.pmf i y)
    (v := fun y i => effW Q ℓ p₀.pmf i y) (fun y i => ?_) (fun i => ?_)
    (infoM_inv_symm hQ hℓ hid p₀ Z) fun i i' => ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with j hj
    have : Real.sqrt (N j) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hj)).ne'
    rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
  · refine (hh i).congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with j hj
    have hs : 0 < Real.sqrt (N j) := Real.sqrt_pos.mpr (by exact_mod_cast hj)
    have hNs : (N j : ℝ) * (Real.sqrt (N j))⁻¹ = Real.sqrt (N j) := by
      nth_rewrite 1 [← Real.mul_self_sqrt (Nat.cast_nonneg (N j))]
      rw [mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
    have h1 := effW_unbiased hℓ hQ hid p₀ (p j).pmf i
    rw [← h1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc _ = ((N j : ℝ) * (Real.sqrt (N j))⁻¹) *
          (outputMarginal Q (p j).pmf y * effW Q ℓ p₀.pmf i y) := by rw [hNs]
      _ = _ := by ring
  · exact (effW_cov hℓ hQ hid p₀ i i').symm

/-- Convergence of the expected bounded-rule loss along local alternatives. -/
theorem effX_loss_tendsto (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {p : ℕ → ProbDist (Fin k)} {p₀ : ProbDist (Fin k)}
    (hp : Tendsto (fun j => (p j).pmf) atTop (𝓝 p₀.pmf)) (Z : Finset (Fin k)) {h : Z → ℝ}
    (h0 : ∀ i, 0 ≤ h i)
    (hh : ∀ i : Z, Tendsto (fun j => Real.sqrt (N j) * (p j).pmf i) atTop (𝓝 (h i)))
    {v : EuclideanSpace ℝ Z → Z → ℝ} (hvc : ∀ i, Continuous fun x => v x i) {η B : ℝ} (hη : 0 < η)
    (hvb : ∀ x i, η ≤ v x i ∧ v x i ≤ B) :
    Tendsto (fun j => EE (outputMarginal Q (p j).pmf) (N j) fun y =>
      ∑ i : Z, phi (Real.sqrt (N j) * (p j).pmf i) (v (effX Q ℓ p₀.pmf Z (N j) y) i)) atTop
      (𝓝 (∫ x, loss h (v x) ∂(gN h (covZ Q p₀.pmf Z)))) := by
  have hweak := effX_weak hℓ hQ hid hN hp Z hh
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hweak
  have hvpos : ∀ x i, 0 < v x i := fun x i => hη.trans_le (hvb x i).1
  have hlogc : ∀ i, Continuous fun x => Real.log (v x i) := fun i =>
    (hvc i).log fun x => (hvpos x i).ne'
  let L : ℝ := |Real.log η| + |Real.log B|
  have hlogb : ∀ x i, |Real.log (v x i)| ≤ L := by
    intro x i
    have h1 := Real.log_le_log hη (hvb x i).1
    have h2 := Real.log_le_log (hvpos x i) (hvb x i).2
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log η), abs_nonneg (Real.log B)]
    · linarith [le_abs_self (Real.log B), abs_nonneg (Real.log η)]
  let fv : Z → BoundedContinuousFunction (EuclideanSpace ℝ Z) ℝ := fun i =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => v x i) (hvc i) B fun x => by
      rw [Real.norm_of_nonneg (hvpos x i).le]; exact (hvb x i).2
  let fl : Z → BoundedContinuousFunction (EuclideanSpace ℝ Z) ℝ := fun i =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.log (v x i)) (hlogc i) L fun x => by
      rw [Real.norm_eq_abs]; exact hlogb x i
  -- expansion of the expected loss for any probability law
  have hexp : ∀ (μ : Measure (EuclideanSpace ℝ Z)) [IsProbabilityMeasure μ] (g : Z → ℝ), (∀ i, 0 ≤ g i) →
      ∫ x, ∑ i, phi (g i) (v x i) ∂μ =
        ∑ i, (g i * Real.log (g i) - g i * ∫ x, fl i x ∂μ - g i + ∫ x, fv i x ∂μ) := by
    intro μ _ g hg
    have i1 : ∀ i, Integrable (fun x => fl i x) μ := fun i => (fl i).integrable μ
    have i2 : ∀ i, Integrable (fun x => fv i x) μ := fun i => (fv i).integrable μ
    have e : ∀ x i, phi (g i) (v x i) = (g i * Real.log (g i) - g i) - g i * fl i x + fv i x := by
      intro x i
      have hfl : fl i x = Real.log (v x i) := rfl
      have hfv : fv i x = v x i := rfl
      rw [phi_expand (hg i) (hvpos x i), hfl, hfv]; ring
    have i3 : ∀ i, Integrable (fun x => (g i * Real.log (g i) - g i) - g i * fl i x) μ := fun i =>
      (integrable_const _).sub ((i1 i).const_mul _)
    have i4 : ∀ i, Integrable (fun x => (g i * Real.log (g i) - g i) - g i * fl i x + fv i x) μ :=
      fun i => (i3 i).add (i2 i)
    simp only [e]
    rw [integral_finsetSum _ fun i _ => i4 i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add (i3 i) (i2 i), integral_sub (integrable_const _) ((i1 i).const_mul _),
      integral_const_mul]
    simp; ring
  have hR : ∫ x, loss h (v x) ∂(gN h (covZ Q p₀.pmf Z)) =
      ∑ i, (h i * Real.log (h i) - h i * ∫ x, fl i x ∂(gN h (covZ Q p₀.pmf Z)) - h i +
        ∫ x, fv i x ∂(gN h (covZ Q p₀.pmf Z))) := hexp _ h h0
  have hL : ∀ j, EE (outputMarginal Q (p j).pmf) (N j) (fun y =>
      ∑ i : Z, phi (Real.sqrt (N j) * (p j).pmf i) (v (effX Q ℓ p₀.pmf Z (N j) y) i)) =
      ∑ i : Z, ((Real.sqrt (N j) * (p j).pmf i) * Real.log (Real.sqrt (N j) * (p j).pmf i) -
        (Real.sqrt (N j) * (p j).pmf i) *
          ∫ x, fl i x ∂(pushM (outputMarginal Q (p j).pmf) (N j) (effX Q ℓ p₀.pmf Z (N j))) -
        (Real.sqrt (N j) * (p j).pmf i) +
          ∫ x, fv i x ∂(pushM (outputMarginal Q (p j).pmf) (N j) (effX Q ℓ p₀.pmf Z (N j)))) := by
    intro j
    haveI := pushM_prob (marg_nonneg' Q (p j)) (marg_sum' Q (p j)) (N j) (effX Q ℓ p₀.pmf Z (N j))
    rw [← hexp _ (fun i : Z => Real.sqrt (N j) * (p j).pmf i)
      fun i => mul_nonneg (Real.sqrt_nonneg _) ((p j).nonneg i)]
    exact EE_eq_integral (marg_nonneg' Q (p j)) (N j) (effX Q ℓ p₀.pmf Z (N j))
      fun x => ∑ i : Z, phi (Real.sqrt (N j) * (p j).pmf i) (v x i)
  simp only [hL]
  rw [hR]
  refine tendsto_finsetSum _ fun i _ => ?_
  have h1 := (Real.continuous_mul_log.tendsto (h i)).comp (hh i)
  exact ((h1.sub ((hh i).mul (hweak (fl i)))).sub (hh i)).add (hweak (fv i))

/-- **Local achievability.** Near every `p₀` there are bounded data-dependent actions whose expected
loss over any rare set `Z` with targets in `[0,B]` is at most `C(Q) + ε`, uniformly for large `n`. -/
theorem core_box (hk : 0 < k) (hℓ : ∀ y x, 0 < ℓ y x) (hQ : PatChan ℓ a Q) (hid : Identifying Q)
    (p₀ : ProbDist (Fin k)) {ε η B : ℝ} (hε : 0 < ε) (hη : 0 < η) (hηB : η ≤ B) :
    ∃ V : Finset (Fin k) → (n : ℕ) → (Fin n → α) → Fin k → ℝ,
      (∀ Z n y i, η ≤ V Z n y i ∧ V Z n y i ≤ B) ∧
      ∃ r : ℝ, 0 < r ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ p : ProbDist (Fin k),
        (∀ i, |p.pmf i - p₀.pmf i| < r) → ∀ Z : Finset (Fin k),
        (∀ i ∈ Z, Real.sqrt n * p.pmf i ≤ B) →
        EE (outputMarginal Q p.pmf) n (fun y => ∑ i ∈ Z, phi (Real.sqrt n * p.pmf i) (V Z n y i)) ≤
          (Cgauss Q).toReal + ε + k * η := by
  classical
  have hB : 0 < B := hη.trans_le hηB
  have hCtop := Cgauss_ne_top hk hℓ hQ hid
  -- smooth rules for every `Z`
  have hrule : ∀ Z : Finset (Fin k), ∃ v : EuclideanSpace ℝ Z → Z → ℝ,
      (∀ i, Continuous fun x => v x i) ∧ (∀ x i, η ≤ v x i ∧ v x i ≤ B) ∧
      ∀ h : Z → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ B) →
        ∫⁻ x, ENNReal.ofReal (loss h (v x)) ∂(gN h (covZ Q p₀.pmf Z)) ≤
          gaussV (covZ Q p₀.pmf Z) + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (Fintype.card Z * η) :=
    fun Z => exists_smooth_rule (covZ_posDef hℓ hQ hid p₀ Z) (half_pos hε) hη hηB
  choose v hvc hvb hvr using hrule
  let V : Finset (Fin k) → (n : ℕ) → (Fin n → α) → Fin k → ℝ := fun Z n y i =>
    if hi : i ∈ Z then v Z (effX Q ℓ p₀.pmf Z n y) ⟨i, hi⟩ else B
  refine ⟨V, fun Z n y i => ?_, ?_⟩
  · simp only [V]; split_ifs with hi
    · exact hvb Z _ _
    · exact ⟨hηB, le_rfl⟩
  by_contra hcon
  push Not at hcon
  -- extract a sequence of counterexamples
  have hseq : ∀ j : ℕ, ∃ n ≥ j, ∃ p : ProbDist (Fin k), (∀ i, |p.pmf i - p₀.pmf i| < 1 / ((j:ℝ) + 1)) ∧
      ∃ Z : Finset (Fin k), (∀ i ∈ Z, Real.sqrt n * p.pmf i ≤ B) ∧
      (Cgauss Q).toReal + ε + k * η <
        EE (outputMarginal Q p.pmf) n (fun y => ∑ i ∈ Z, phi (Real.sqrt n * p.pmf i) (V Z n y i)) :=
    fun j => hcon _ (by positivity) j
  choose n hn p hp Zs hZ hbad using hseq
  -- a fixed `Z` occurs infinitely often
  obtain ⟨Z, hZinf⟩ : ∃ Z, ∃ᶠ j in atTop, Zs j = Z := by
    by_contra hno
    push Not at hno
    have : ∀ᶠ j : ℕ in atTop, ∀ Z, Zs j ≠ Z := eventually_all.mpr hno
    obtain ⟨j, hj⟩ := this.exists
    exact hj _ rfl
  obtain ⟨φ₁, hφ₁, hZφ⟩ := extraction_of_frequently_atTop hZinf
  -- compactness of the scaled rare coordinates
  let H : ℕ → Z → ℝ := fun j i => Real.sqrt (n (φ₁ j)) * (p (φ₁ j)).pmf i
  have hHmem : ∀ j, H j ∈ Set.pi univ fun _ : Z => Icc (0:ℝ) B := fun j i _ =>
    ⟨mul_nonneg (Real.sqrt_nonneg _) ((p _).nonneg _), hZ (φ₁ j) i (by rw [hZφ j]; exact i.2)⟩
  obtain ⟨h, hhmem, φ₂, hφ₂, hhlim⟩ :=
    (isCompact_univ_pi fun _ : Z => isCompact_Icc (a := (0:ℝ)) (b := B)).tendsto_subseq hHmem
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ : Tendsto φ atTop atTop := (hφ₁.comp hφ₂).tendsto_atTop
  have hnlim : Tendsto (fun j => n (φ j)) atTop atTop :=
    (tendsto_atTop_mono hn tendsto_id).comp hφ
  have hplim : Tendsto (fun j => (p (φ j)).pmf) atTop (𝓝 p₀.pmf) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have h1 : Tendsto (fun j => (p j).pmf i) atTop (𝓝 (p₀.pmf i)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.dist_eq]; exact (hp j i).le
    exact h1.comp hφ
  have hh0 : ∀ i, 0 ≤ h i ∧ h i ≤ B := fun i => hhmem i (mem_univ i)
  have hhl : ∀ i : Z, Tendsto (fun j => Real.sqrt (n (φ j)) * (p (φ j)).pmf i) atTop (𝓝 (h i)) :=
    fun i => (tendsto_pi_nhds.mp hhlim) i
  -- the limiting targets vanish at `p₀`, so `Z ⊆ Z(p₀)`
  have hZsub : Z ⊆ zeroSet p₀.pmf := by
    intro i hi
    rw [mem_zeroSet]
    have h1 := (tendsto_inv_sqrt hnlim).mul (hhl ⟨i, hi⟩)
    rw [zero_mul] at h1
    have h2 : Tendsto (fun j => (p (φ j)).pmf i) atTop (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [hnlim.eventually_gt_atTop 0] with j hj
      have : Real.sqrt (n (φ j)) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hj)).ne'
      rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]
    exact tendsto_nhds_unique (tendsto_pi_nhds.mp hplim i) h2
  have hlim := effX_loss_tendsto hℓ hQ hid hnlim hplim Z (fun i => (hh0 i).1) hhl (hvc Z) hη (hvb Z)
  -- the limit risk
  have hrisk : ∫ x, loss h (v Z x) ∂(gN h (covZ Q p₀.pmf Z)) ≤ (Cgauss Q).toReal + ε / 2 + k * η := by
    have hcont : Continuous fun x => loss h (v Z x) := by
      unfold loss
      refine continuous_finsetSum _ fun i _ => ?_
      have e : (fun x => phi (h i) (v Z x i)) = fun x =>
          h i * Real.log (h i) - h i * Real.log (v Z x i) - h i + v Z x i :=
        funext fun x => phi_expand (hh0 i).1 (hη.trans_le (hvb Z x i).1)
      rw [e]
      have := (hvc Z i).log fun x => (hη.trans_le (hvb Z x i).1).ne'
      exact ((continuous_const.sub (continuous_const.mul this)).sub continuous_const).add (hvc Z i)
    have hnn : ∀ x, 0 ≤ loss h (v Z x) := fun x =>
      loss_nonneg (fun i => (hh0 i).1) fun i => hη.trans_le (hvb Z x i).1
    have h1 := hvr Z h hh0
    have h2 : gaussV (covZ Q p₀.pmf Z) ≤ Cgauss Q := by
      rcases Z.eq_empty_or_nonempty with hE | hne
      · subst hE
        refine le_trans (le_of_eq ?_) bot_le
        refine le_antisymm ((gaussV_le_sum (covZ_posDef hℓ hQ hid p₀ ∅).posSemidef).trans ?_) bot_le
        simp
      · exact gaussV_covZ_le hℓ hQ hid p₀ hZsub hne
    have hcard : (Fintype.card Z : ℝ) ≤ k := by
      have := Finset.card_le_univ Z
      rw [Fintype.card_fin] at this
      rw [Fintype.card_coe]; exact_mod_cast this
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hcont.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans ?_)
    calc _ ≤ Cgauss Q + ENNReal.ofReal (ε / 2) + ENNReal.ofReal (k * η) := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hCtop]
  have hev := hlim.eventually_lt_const (lt_of_le_of_lt hrisk
    (by linarith : (Cgauss Q).toReal + ε / 2 + k * η < (Cgauss Q).toReal + ε + k * η))
  obtain ⟨j, hj⟩ := hev.exists
  have hb := hbad (φ j)
  have hZj : Zs (φ j) = Z := hZφ (φ₂ j)
  rw [hZj] at hb
  refine absurd hj (not_lt.mpr (hb.le.trans (le_of_eq ?_)))
  congr 1
  funext y
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [V, dif_pos i.2]

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
