import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellTrueWord
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageChebyshev

/-! Theorem 1, Step 2. Per-type decoding bound at a fixed key. The
decoder can decide in favor of messages outside the type under study. -/

open InfoTheory InfoTheory.Bridge Real Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u
variable {Y : Type u} [Fintype Y] {I : Type*} [Fintype I] {n M : ℕ}

/-- Finite change of measure on disjoint decoding cells. A closed
likelihood cutoff includes all ties. -/
theorem multiType_change (Q : ProbDist Y) (R : Fin M → Fin n → ProbDist Y)
    (dec : (Fin n → Y) → Fin M) (J : Finset (Fin M)) (hj : J.Nonempty)
    {γ ε δ : ℝ} (hd : 0 < δ)
    (herr : ∀ j ∈ J, (∑ y, if dec y ≠ j then (trueWordLaw (R j)).pmf y else 0) ≤ ε)
    (hcdf : ∀ j ∈ J, ε + δ ≤ multiTrueMiss Q (R j) γ) :
    log J.card ≤ γ - log δ := by
  let N := iidDist Q n
  let cell := fun j => ∑ y, if dec y = j then N.pmf y else 0
  have hsum : ∑ j, cell j = 1 := by
    unfold cell
    rw [sum_comm]
    simp [N.sum_one]
  have hcell (j : Fin M) (h : j ∈ J) : δ ≤ exp γ * cell j := by
    have he : multiTrueMiss Q (R j) γ ≤
        (∑ y, if dec y ≠ j then (trueWordLaw (R j)).pmf y else 0) + exp γ * cell j := by
      unfold multiTrueMiss cell
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      by_cases hy : dec y = j
      · rw [ite_eq_left hy, ite_eq_right (not_ne_iff.mpr hy), zero_add]
        split
        · next hle => exact hle
        · exact mul_nonneg (exp_pos _).le (N.nonneg y)
      · rw [ite_eq_left hy, ite_eq_right hy, mul_zero, add_zero]
        split <;> first | exact le_rfl | exact ProbDist.nonneg _ _
    linarith only [he,herr j h,hcdf j h]
  have h : (J.card:ℝ) * δ ≤ exp γ := by
    calc
      _ = ∑ _ ∈ J, δ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ j ∈ J, exp γ * cell j := sum_le_sum hcell
      _ ≤ ∑ j, exp γ * cell j := sum_le_sum_of_subset_of_nonneg (subset_univ J) (by
        intro j _ _
        refine mul_nonneg (exp_pos _).le (sum_nonneg fun y _ => ?_)
        split <;> first | exact le_rfl | exact N.nonneg _)
      _ = _ := by rw [← mul_sum, hsum, mul_one]
  have hj' : (0:ℝ) < J.card := Nat.cast_pos.mpr hj.card_pos
  rw [← Real.log_le_iff_le_exp (mul_pos hj' hd),Real.log_mul hj'.ne' hd.ne'] at h
  exact le_sub_iff_add_le.mpr h

private theorem missMono (Q : ProbDist Y) (R : Fin n → ProbDist Y) :
    Monotone (multiTrueMiss Q R) := by
  intro a b hab
  refine sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) ((iidDist Q n).nonneg y)
  split
  · next ha => rw [ite_eq_left (ha.trans h)]
  · split <;> first | exact le_rfl | exact ProbDist.nonneg _ _

/-- Unconditional small-variance branch including identically constant
scores. All moments are for the actual heterogeneous product. -/
theorem multiType_chebyshev (Q : ProbDist Y) (R : Fin n → ProbDist Y)
    (hQ : ∀ y, 0 < Q.pmf y) {ε : ℝ} (he : ε < 1) :
    ε + (1-ε)/2 ≤ multiTrueMiss Q R
      ((∑ i, trueRowMean Q (R i)) + √(2/(1-ε)) * √(∑ i, trueRowVar Q (R i))) := by
  let L := fun y : Fin n → Y => ∑ i, trueRowLog Q (R i) (y i)
  have hm : finiteMean (trueWordLaw R) L = ∑ i, trueRowMean Q (R i) :=
    (trueWord_moments Q R).1
  have hv : finiteVariance (trueWordLaw R) L = ∑ i, trueRowVar Q (R i) := by
    rw [finiteVariance,hm]
    exact (trueWord_moments Q R).2
  have hε := sub_pos.mpr he
  have h := average_score_chebyshev (trueWordLaw R) L (sub_pos.mpr he)
  rw [hm,hv, sub_sub_cancel, ← div_mul_eq_mul_div, Real.sqrt_mul (by positivity)] at h
  rw [multiTrueMiss_cdf Q R hQ]
  simpa only [L, mul_ite, mul_one, mul_zero] using h

/-- A single threshold offset works uniformly over all word lengths
and all row selections. Petrov is needed only in the large-variance case. -/
theorem multiType_surplus (P : I → ProbDist Y) (Q : ProbDist Y)
    (hQ : ∀ y, 0 < Q.pmf y) {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    {C : ℝ} (hc : 0 < C) (hBE : PetrovIndependentRows.{u} C) :
    ∃ H > 0, ∀ (n : ℕ) (x : Fin n → I),
      let μ := ∑ i, trueRowMean Q (P (x i))
      let σ := √(∑ i, trueRowVar Q (P (x i)))
      ε + ((1-ε)/2)/(1+σ) ≤ multiTrueMiss Q (P ∘ x)
        (μ + gaussQinv (1-ε)*σ + H) := by
  obtain ⟨B,hB⟩ := trueRow_bound Q P
  let z := gaussQinv (1-ε)
  let p := gaussianPdf1D 1 (|z|+1)
  let c := (1-ε)/2
  let D := (C*|B| + c)/p
  let A := √(2/(1-ε))
  have hp : 0 < p := gaussianPdf1D_pos (by norm_num) _
  have hcp : 0 < c := half_pos (sub_pos.mpr he')
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 ≤ A := sqrt_nonneg _
  let H := D + (A+|z|)*D
  have hH : D ≤ H := le_add_of_nonneg_right (by positivity)
  refine ⟨H,hD.trans_le hH,?_⟩
  intro n x μ σ
  have hσ : 0 ≤ σ := sqrt_nonneg _
  by_cases hs : σ ≤ D
  · have hlo := multiType_chebyshev Q (P ∘ x) hQ he'
    refine (add_le_add le_rfl (div_le_self hcp.le (by linarith : 1 ≤ 1+σ))).trans
      (hlo.trans (missMono Q (P ∘ x) ?_))
    change μ + A * σ ≤ μ + z * σ + H
    unfold H
    nlinarith only [hD, mul_le_mul_of_nonneg_left hs (add_nonneg hA (abs_nonneg z)),
      mul_le_mul_of_nonneg_right (neg_le_abs z) hσ]
  have hs' := lt_of_not_ge hs
  have hs₀ : 0 < σ := hD.trans hs'
  have hσ₂ : 0 < ∑ i, trueRowVar Q ((P ∘ x) i) := Real.sqrt_pos.mp hs₀
  let t := z + D / σ
  have ht : z ≤ t := le_add_of_nonneg_right (by positivity)
  have ht' : t ≤ |z|+1 := add_le_add (le_abs_self _) ((div_le_one hs₀).mpr hs'.le)
  have hinc : p * (t - z) ≤ stdNormalCDF t - stdNormalCDF z :=
    (normalCDF_increment_bounds ht (K := |z|+1) (by linarith [neg_abs_le z]) ht').1
  have hz : stdNormalCDF z = 1 - (1 - ε) := gaussQinv_cdf (sub_pos.mpr he') (by linarith)
  have hscale : p * (t - z) = (C*|B| + c)/σ := by
    unfold t D
    field_simp
    ring
  have hbe := (abs_le.mp (multiTrueMiss_berry hc hBE Q (P ∘ x) hQ
    (fun i => hB (x i)) hσ₂ t)).1
  change -(C*B/σ) ≤ multiTrueMiss Q (P ∘ x) (μ + σ*t) - stdNormalCDF t at hbe
  refine le_trans (b := multiTrueMiss Q (P ∘ x) (μ + σ*t)) ?_ (missMono Q (P ∘ x) ?_)
  · have hb := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self B) hc.le) hs₀.le
    have hec := div_le_div_of_nonneg_left hcp.le hs₀ (by linarith : σ ≤ 1+σ)
    rw [hscale,add_div] at hinc
    linarith only [hinc,hz,hbe,hb,hec]
  · change μ + σ*t ≤ μ + z*σ + H
    unfold t
    rw [mul_add, mul_div_cancel₀ _ hs₀.ne']
    linarith only [hH]

/-- The per-type bound for any nonempty subset of messages with common
active counts. The constant depends on the channel, ε and the universal
Berry–Esseen constant, uniformly over blocklengths, codes and keys. -/
theorem multiType_log [DecidableEq I] (P : Option I → ProbDist Y)
    (hQ : ∀ y, 0 < (P none).pmf y) {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    {C : ℝ} (hc : 0 < C) (hBE : PetrovIndependentRows.{u} C) :
    ∃ K : ℝ, ∀ (n M : ℕ) (enc : Fin M → Fin n → Option I)
      (dec : (Fin n → Y) → Fin M) (J : Finset (Fin M)) (m : I → ℕ), J.Nonempty →
      (∀ j ∈ J, ∀ i, (univ.filter fun k => enc j k = some i).card = m i) →
      (∀ j ∈ J, (∑ y, if dec y ≠ j then (trueWordLaw (P ∘ enc j)).pmf y else 0) ≤ ε) →
      let μ := ∑ i, (m i:ℝ) * trueRowMean (P none) (P (some i))
      let V := ∑ i, (m i:ℝ) * trueRowVar (P none) (P (some i))
      log J.card ≤ μ + gaussQinv (1-ε) * √V + K + log ((n:ℝ)+2) := by
  obtain ⟨H,_,hs⟩ := multiType_surplus P (P none) hQ he he' hc hBE
  let v := fun i => trueRowVar (P none) (P i)
  let B := ∑ i, v i
  let c := (1-ε)/2
  have hb : 0 ≤ B := sum_nonneg fun i _ => trueRowVar_nonneg _ _
  have hcp : 0 < c := half_pos (sub_pos.mpr he')
  refine ⟨H - log c + log (B+2), ?_⟩
  intro n M enc dec J m hJ hcount herr μ V
  have hstats (j) (hj : j ∈ J) :
      (∑ i, trueRowMean (P none) (P (enc j i))) = μ ∧
      (∑ i, v (enc j i)) = V := by
    have h := trueWord_composition P (enc j) hQ
    dsimp only at h
    simp_rw [hcount j hj] at h
    exact h
  have hδ : 0 < c / (1+√V) := by positivity
  let γ := μ + gaussQinv (1-ε)*√V + H
  have hgain (j) (hj : j ∈ J) : ε + c/(1+√V) ≤ multiTrueMiss (P none) (P ∘ enc j) γ := by
    have ht := hs n (enc j)
    dsimp only at ht
    have hv : (∑ i, trueRowVar (P none) (P (enc j i))) = V := (hstats j hj).2
    rw [(hstats j hj).1, hv] at ht
    exact ht
  have h := multiType_change (P none) (fun j => P ∘ enc j) dec J hJ hδ herr hgain
  obtain ⟨j,hj⟩ := hJ
  have hv : V ≤ (n:ℝ) * B := by
    rw [← (hstats j hj).2]
    calc
      _ ≤ ∑ _ : Fin n, B := sum_le_sum fun i _ =>
        single_le_sum (f := v) (fun k _ => trueRowVar_nonneg _ _) (mem_univ (enc j i))
      _ = _ := by simp [nsmul_eq_mul]
  have hroot : √V ≤ (n:ℝ) * B + 1 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [hv, mul_nonneg (Nat.cast_nonneg n) hb, sq_nonneg ((n:ℝ)*B)]
  have hle : 1 + √V ≤ (B+2)*((n:ℝ)+2) := by
    nlinarith only [hroot,hb,Nat.cast_nonneg (α := ℝ) n]
  have hl := Real.log_le_log (by positivity : 0 < 1+√V) hle
  rw [Real.log_mul (by positivity) (by positivity)] at hl
  rw [Real.log_div hcp.ne' (by positivity)] at h
  unfold γ at h
  linarith only [h,hl]

end

open Lean in
run_cmd do
  for decl in [``multiType_change, ``missMono, ``multiType_chebyshev,
      ``multiType_surplus, ``multiType_log] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
