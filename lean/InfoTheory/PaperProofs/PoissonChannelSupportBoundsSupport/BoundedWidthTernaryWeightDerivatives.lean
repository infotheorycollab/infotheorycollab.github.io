import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryGram
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Weight derivatives of the Poisson divergence contrasts

A signed perturbation of the weights preserves positivity on a neighborhood
of the binary face. The endpoint likelihood sum controls the countable
series after differentiation.
-/

open Set
open scoped Topology
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

private theorem relativeTerm_affine_hasDerivAt (P Q D s : ℝ) (hQ : 0 < Q + s * D) :
    HasDerivAt (fun r : ℝ => relativeTerm P (Q + r * D))
      (D - P * (D / (Q + s * D))) s := by
  have hmix : HasDerivAt (fun r : ℝ => Q + r * D) D s := by
    simpa using ((hasDerivAt_id s).mul_const D).const_add Q
  have hlog := (hmix.log hQ.ne').const_sub (Real.log P)
  unfold relativeTerm
  convert ((hlog.const_mul P).sub_const P).add hmix using 1
  ring

/-- Differentiating relative entropy in an affine signed output direction.
The summable envelope controls both the direction and the tested row. -/
private theorem hasDerivAt_relativeEntropy_affine {P Q D S : ℕ → ℝ}
    {ε M C K : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hS : Summable S) (hs : ∀ y, 0 < S y)
    (hP : ∀ y, 0 ≤ P y ∧ P y ≤ C * S y)
    (hQ : ∀ y, ε * S y ≤ Q y ∧ Q y ≤ M * S y)
    (hD : ∀ y, |D y| ≤ K * S y) :
    HasDerivAt (fun s : ℝ => countableRelativeEntropy P (fun y => Q y + s * D y))
      (∑' y, (D y - P y * (D y / Q y))) 0 := by
  let δ := ε / (2 * (K + 1))
  let I := Ioo (-δ) δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδK : δ * K ≤ ε / 2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [hε]
  have hlower (y : ℕ) (s : ℝ) (ht : s ∈ I) : (ε / 2) * S y ≤ Q y + s * D y := by
    have habs : |s| ≤ δ := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    have hprod : |s * D y| ≤ (ε / 2) * S y := calc
      |s * D y| = |s| * |D y| := abs_mul _ _
      _ ≤ δ * (K * S y) := mul_le_mul habs (hD y) (abs_nonneg _) hδ.le
      _ = (δ * K) * S y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδK (hs y).le
    linarith only [(hQ y).1, (abs_le.mp hprod).1]
  have hpos (y : ℕ) (s : ℝ) (ht : s ∈ I) : 0 < Q y + s * D y :=
    (mul_pos (half_pos hε) (hs y)).trans_le (hlower y s ht)
  have hzero : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hsum0 : Summable (fun y => relativeTerm (P y) (Q y)) := by
    refine Summable.of_nonneg_of_le (fun y => relativeTerm_nonneg (hP y).1 ?_)
      (fun y => ?_) ((hS.mul_left C).mul_left (C / ε) |>.add (hS.mul_left M))
    · exact (mul_pos hε (hs y)).trans_le (hQ y).1
    · have hQpos := (mul_pos hε (hs y)).trans_le (hQ y).1
      rcases (hP y).1.eq_or_lt with hy | hy
      · simp only [← hy, relativeTerm, zero_mul, sub_zero, zero_add]
        have hnn : 0 ≤ C / ε * (C * S y) :=
          mul_nonneg (div_nonneg hC hε.le) (mul_nonneg hC (hs y).le)
        linarith only [(hQ y).2, hnn]
      · have hrat : P y / Q y ≤ C / ε := by
          calc
            _ ≤ (C * S y) / (ε * S y) :=
              div_le_div₀ (mul_nonneg hC (hs y).le) (hP y).2
                (mul_pos hε (hs y)) (hQ y).1
            _ = _ := by field_simp [(hs y).ne']
        have hlog : Real.log (P y) - Real.log (Q y) ≤ C / ε := by
          rw [← Real.log_div hy.ne' hQpos.ne']
          linarith only [Real.log_le_sub_one_of_pos (div_pos hy hQpos), hrat]
        unfold relativeTerm
        have hl := mul_le_mul_of_nonneg_left hlog hy.le
        have hu := mul_le_mul_of_nonneg_right (hP y).2 (div_nonneg hC hε.le)
        nlinarith only [hl, hu, (hQ y).2, hy.le]
  let B := fun y => (K + (C / (ε / 2)) * K) * S y
  have hbound (y : ℕ) (s : ℝ) (ht : s ∈ I) :
      ‖D y - P y * (D y / (Q y + s * D y))‖ ≤ B y := by
    have hrat : P y / (Q y + s * D y) ≤ C / (ε / 2) := by
      calc
        _ ≤ (C * S y) / ((ε / 2) * S y) :=
          div_le_div₀ (mul_nonneg hC (hs y).le) (hP y).2
            (mul_pos (half_pos hε) (hs y)) (hlower y s ht)
        _ = _ := by field_simp [(hs y).ne']
    have hrat_nonneg : 0 ≤ P y / (Q y + s * D y) :=
      div_nonneg (hP y).1 (hpos y s ht).le
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |D y| + |P y * (D y / (Q y + s * D y))| := abs_sub _ _
      _ = |D y| + (P y / (Q y + s * D y)) * |D y| := by
        rw [abs_mul, abs_of_nonneg (hP y).1, abs_div, abs_of_pos (hpos y s ht)]
        ring
      _ ≤ K * S y + (C / (ε / 2)) * (K * S y) :=
        add_le_add (hD y) (mul_le_mul hrat (hD y) (abs_nonneg _) (by positivity))
      _ = B y := by unfold B; ring
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun y s => relativeTerm (P y) (Q y + s * D y))
    (g' := fun y s => D y - P y * (D y / (Q y + s * D y))) (u := B)
    (hS.mul_left _) (show IsOpen I from isOpen_Ioo)
    (show IsPreconnected I from isPreconnected_Ioo)
    (fun y s ht => relativeTerm_affine_hasDerivAt (P y) (Q y) (D y) s (hpos y s ht))
    hbound hzero (by simpa only [zero_mul, add_zero] using hsum0) hzero
  simpa only [countableRelativeEntropy, zero_mul, add_zero] using h

private theorem poissonTernaryRowDiv_hasDerivAt_weights {lo u hi p v p' q' : ℝ}
    (hlo : 0 < lo) (hlu : lo ≤ u) (huh : u ≤ hi) (hlv : lo ≤ v) (hvh : v ≤ hi)
    (hpl : 1 / 4 ≤ p) (hpr : p ≤ 3 / 4) :
    let Q := fun y => (1 - p) * poissonPmf lo y + p * poissonPmf hi y
    let D := fun y => p' * (poissonPmf hi y - poissonPmf lo y) +
      q' * (poissonPmf u y - poissonPmf lo y)
    let d := fun y => D y - poissonPmf v y * (D y / Q y)
    HasDerivAt (fun s : ℝ => poissonKL v (fun y => Q y + s * D y)) (∑' y, d y) 0 ∧
      Summable d := by
  intro Q D
  let S := fun y => poissonPmf lo y + poissonPmf hi y
  let M := Real.exp ((hi - lo) ^ 2 / lo)
  let K := |p'| + |q'| * M
  have hM : 1 ≤ M := Real.one_le_exp (by positivity)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hK : 0 ≤ K := by positivity
  have hhi := hlo.trans_le (hlu.trans huh)
  have hS := (poissonPmf_hasSum_one hlo.le).summable.add (poissonPmf_hasSum_one hhi.le).summable
  have hSpos (y : ℕ) : 0 < S y := add_pos (poissonPmf_pos hlo y) (poissonPmf_pos hhi y)
  have hrow₀ (y : ℕ) : poissonPmf lo y ≤ S y := le_add_of_nonneg_right (poissonPmf_nonneg hhi.le y)
  have hQ (y : ℕ) : (1 / 4 : ℝ) * S y ≤ Q y ∧ Q y ≤ S y := by
    dsimp only [S, Q]
    constructor
    · nlinarith only [mul_nonneg (show 0 ≤ 1 - p - 1 / 4 by linarith) (poissonPmf_nonneg hlo.le y),
        mul_nonneg (show 0 ≤ p - 1 / 4 by linarith) (poissonPmf_nonneg hhi.le y)]
    · nlinarith only [mul_nonneg (show 0 ≤ p by linarith) (poissonPmf_nonneg hlo.le y),
        mul_nonneg (show 0 ≤ 1 - p by linarith) (poissonPmf_nonneg hhi.le y)]
  have hD (y : ℕ) : |D y| ≤ K * S y := by
    have he : |poissonPmf hi y - poissonPmf lo y| ≤ S y := by
      dsimp only [S]
      exact abs_le.mpr ⟨by linarith [poissonPmf_nonneg hhi.le y], by linarith [poissonPmf_nonneg hlo.le y]⟩
    have hm : |poissonPmf u y - poissonPmf lo y| ≤ M * S y := by
      have hu := poissonPmf_mid_le_endpoint_sum hlo hlu huh y
      have hl := (hrow₀ y).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hM (hSpos y).le)
      exact abs_le.mpr ⟨by linarith [poissonPmf_nonneg (hlo.trans_le hlu).le y],
        by linarith [poissonPmf_nonneg hlo.le y]⟩
    dsimp only [D]
    calc
      _ ≤ |p' * (poissonPmf hi y - poissonPmf lo y)| +
          |q' * (poissonPmf u y - poissonPmf lo y)| := abs_add_le _ _
      _ ≤ |p'| * S y + |q'| * (M * S y) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left he (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
      _ = K * S y := by unfold K; ring
  have hrow {x : ℝ} (hlx : lo ≤ x) (hxh : x ≤ hi) (y : ℕ) :
      0 ≤ poissonPmf x y ∧ poissonPmf x y ≤ M * S y :=
    ⟨poissonPmf_nonneg (hlo.trans_le hlx).le y, poissonPmf_mid_le_endpoint_sum hlo hlx hxh y⟩
  have hv := hasDerivAt_relativeEntropy_affine (ε := 1 / 4) (M := 1)
    (by norm_num) hM₀ hK hS hSpos (hrow hlv hvh)
    (by simpa only [one_mul] using hQ) hD
  have hsum (x : ℝ) (hx : ∀ y, 0 ≤ poissonPmf x y ∧ poissonPmf x y ≤ M * S y) :
      Summable (fun y => D y - poissonPmf x y * (D y / Q y)) := by
    apply Summable.of_norm_bounded (hS.mul_left (K + 4 * M * K))
    intro y
    have hQpos : 0 < Q y := (mul_pos (by norm_num) (hSpos y)).trans_le (hQ y).1
    have hrat : poissonPmf x y / Q y ≤ 4 * M := by
      apply (div_le_iff₀ hQpos).2
      exact (hx y).2.trans (by nlinarith only [mul_le_mul_of_nonneg_left (hQ y).1 hM₀])
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |D y| + |poissonPmf x y * (D y / Q y)| := abs_sub _ _
      _ = |D y| + (poissonPmf x y / Q y) * |D y| := by
        rw [abs_mul, abs_of_nonneg (hx y).1, abs_div, abs_of_pos hQpos]
        ring
      _ ≤ K * S y + (4 * M) * (K * S y) :=
        add_le_add (hD y) (mul_le_mul hrat (hD y) (abs_nonneg _) (by positivity))
      _ = _ := by ring
  exact ⟨hv, hsum v (hrow hlv hvh)⟩

/-- At the binary face, the actual divergence contrast against the lower
endpoint has the Gram derivative in an arbitrary two-weight direction. -/
theorem poissonTernaryContrast_hasDerivAt_weights {lo u hi p v p' q' : ℝ}
    (hlo : 0 < lo) (hlu : lo ≤ u) (huh : u ≤ hi) (hlv : lo ≤ v) (hvh : v ≤ hi)
    (hpl : 1 / 4 ≤ p) (hpr : p ≤ 3 / 4) :
    let Q := fun y => (1 - p) * poissonPmf lo y + p * poissonPmf hi y
    let D := fun y => p' * (poissonPmf hi y - poissonPmf lo y) +
      q' * (poissonPmf u y - poissonPmf lo y)
    HasDerivAt (fun s : ℝ =>
      poissonKL v (fun y => Q y + s * D y) - poissonKL lo (fun y => Q y + s * D y))
      (-(∑' y, (poissonPmf v y - poissonPmf lo y) * D y / Q y)) 0 := by
  intro Q D
  have hv := poissonTernaryRowDiv_hasDerivAt_weights (p' := p') (q' := q') hlo hlu huh hlv hvh hpl hpr
  have hl := poissonTernaryRowDiv_hasDerivAt_weights (p' := p') (q' := q') hlo hlu huh le_rfl
    (hlu.trans huh) hpl hpr
  have h := hv.1.sub hl.1
  rw [← hv.2.tsum_sub hl.2] at h
  have heq (y : ℕ) :
      D y - poissonPmf v y * (D y / Q y) - (D y - poissonPmf lo y * (D y / Q y)) =
        -((poissonPmf v y - poissonPmf lo y) * D y / Q y) := by ring
  change HasDerivAt _
    (tsum fun y => D y - poissonPmf v y * (D y / Q y) - (D y - poissonPmf lo y * (D y / Q y))) 0 at h
  simp_rw [heq] at h
  rw [tsum_neg] at h
  exact h

/-- At a binary prior, the differential of mutual information in
any direction moving the endpoint and middle weights is the corresponding
linear combination of the two divergence contrasts. -/
theorem poissonTernaryObjective_hasDerivAt_weights_at_binary {lo u hi p dp dq : ℝ}
    (hlo : 0 < lo) (hlu : lo ≤ u) (huh : u ≤ hi)
    (hpl : 1 / 4 ≤ p) (hpr : p ≤ 3 / 4) :
    let Q := fun y => (1 - p) * poissonPmf lo y + p * poissonPmf hi y
    let D := fun y => dp * (poissonPmf hi y - poissonPmf lo y) +
      dq * (poissonPmf u y - poissonPmf lo y)
    HasDerivAt (fun s : ℝ =>
      (1 - (p + s * dp) - s * dq) * poissonKL lo (fun y => Q y + s * D y) +
        s * dq * poissonKL u (fun y => Q y + s * D y) +
        (p + s * dp) * poissonKL hi (fun y => Q y + s * D y))
      (dp * (poissonKL hi Q - poissonKL lo Q) + dq * (poissonKL u Q - poissonKL lo Q)) 0 := by
  intro Q D
  have hD₀ := poissonTernaryRowDiv_hasDerivAt_weights (p' := dp) (q' := dq) hlo hlu huh
    le_rfl (hlu.trans huh) hpl hpr
  have hD₁ := poissonTernaryRowDiv_hasDerivAt_weights (p' := dp) (q' := dq) hlo hlu huh
    hlu huh hpl hpr
  have hD₂ := poissonTernaryRowDiv_hasDerivAt_weights (p' := dp) (q' := dq) hlo hlu huh
    (hlu.trans huh) le_rfl hpl hpr
  have hp₀ := (hasDerivAt_id (0 : ℝ)).mul_const dp |>.const_add p
  have hp₁ := (hasDerivAt_id (0 : ℝ)).mul_const dq
  have hp₂ := (hp₀.const_sub 1).sub hp₁
  have hh := ((hp₂.mul hD₀.1).add (hp₁.mul hD₁.1)).add (hp₀.mul hD₂.1)
  have hQpos (y : ℕ) : 0 < Q y := by
    dsimp [Q]
    have hp : 0 < p := by linarith
    have h1p : 0 < 1 - p := by linarith
    exact add_pos (mul_pos h1p (poissonPmf_pos hlo y))
      (mul_pos hp (poissonPmf_pos (hlo.trans_le (hlu.trans huh)) y))
  let d₀ := fun y => D y - poissonPmf lo y * (D y / Q y)
  let d₂ := fun y => D y - poissonPmf hi y * (D y / Q y)
  have hcancel : (1 - p) * (∑' y, d₀ y) + p * (∑' y, d₂ y) = 0 := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← (hD₀.2.mul_left (1 - p)).tsum_add (hD₂.2.mul_left p)]
    have hterm (y : ℕ) : (1 - p) * d₀ y + p * d₂ y = 0 := by
      have heq : (1 - p) * d₀ y + p * d₂ y = D y - Q y * (D y / Q y) := by
        dsimp [d₀, d₂, Q]
        ring
      rw [heq, mul_div_cancel₀ _ (hQpos y).ne', sub_self]
    change (tsum fun y => (1 - p) * d₀ y + p * d₂ y) = 0
    simp only [hterm, tsum_zero]
  have hclean : HasDerivAt (fun s : ℝ =>
      (1 - (p + s * dp) - s * dq) * poissonKL lo (fun y => Q y + s * D y) +
        s * dq * poissonKL u (fun y => Q y + s * D y) +
        (p + s * dp) * poissonKL hi (fun y => Q y + s * D y))
      ((-dp - dq) * poissonKL lo Q + (1 - p) * (∑' y, d₀ y) +
        dq * poissonKL u Q + (dp * poissonKL hi Q + p * (∑' y, d₂ y))) 0 := by
    convert hh using 1
    · rfl
    · simp only [id_eq, one_mul, zero_mul, mul_zero, sub_zero, add_zero, zero_add, Pi.sub_apply]
      ring
  have hc : (-dp - dq) * poissonKL lo Q + (1 - p) * (∑' y, d₀ y) +
        dq * poissonKL u Q + (dp * poissonKL hi Q + p * (∑' y, d₂ y)) =
      dp * (poissonKL hi Q - poissonKL lo Q) + dq * (poissonKL u Q - poissonKL lo Q) := by
    linarith only [hcancel]
  exact hc ▸ hclean

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonTernaryContrast_hasDerivAt_weights,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonTernaryObjective_hasDerivAt_weights_at_binary] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
