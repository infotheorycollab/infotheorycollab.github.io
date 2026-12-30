import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Cleanup
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.TailCount
import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.NullBudget

/-! Deterministic analysis of the screening rounds, used in Theorem 1. -/

open MeasureTheory Real Filter Finset
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

variable {n p : ℕ}

/-- The active set `A_r` of Algorithm 1. -/
def activeSet (k : ℕ) (S : Finset (Fin p)) (ω : Sample n p) (r : ℕ) : Finset (Fin p) :=
  screeningActive ω.1 (observation S ω) (parT p k) univ r

theorem inter_union_sdiff_self (A S : Finset (Fin p)) : (A ∩ S) ∪ (A \ S) = A := by
  ext j; rw [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

theorem disjoint_inter_sdiff_self (A S : Finset (Fin p)) : Disjoint (A ∩ S) (A \ S) :=
  disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2

theorem activeSet_mono (k : ℕ) (S : Finset (Fin p)) (ω : Sample n p) : Monotone (activeSet k S ω) :=
  monotone_nat_of_le_succ fun _ _ hj => mem_screeningStep.mpr (Or.inl hj)

/-- One round, counted through `N`: at most the drifted coordinates are lost. -/
theorem step_count {k : ℕ} (hnk : 0 < √((n:ℝ)*k)) {S A : Finset (Fin p)} {ω : Sample n p}
    {η y D : ℝ} (hl : 0 < parEll p k) (hr : screeningResidual ω.1 (observation S ω) A ≠ 0)
    (hcut : parT p k * ‖screeningResidual ω.1 (observation S ω) A‖ / √((n:ℝ)*k) ≤
      parB p k - (y - η)/√(parEll p k))
    (hdrift : ∀ T ⊆ S \ (A ∩ S), (∀ j ∈ T, η / √(parEll p k) < |scoreDrift k S A ω j|) →
      (T.card : ℝ) ≤ D) :
    (tailCount k S ω (y - 2*η) : ℝ) - D ≤
      ((screeningStep ω.1 (observation S ω) (parT p k) univ A ∩ S).card : ℝ) := by
  classical
  set A' := screeningStep ω.1 (observation S ω) (parT p k) univ A with hA'
  let T : Finset (Fin p) := {j ∈ S \ (A ∩ S) | η / √(parEll p k) < |scoreDrift k S A ω j|}
  have hTc : (T.card : ℝ) ≤ D := hdrift T (filter_subset _ _) fun j hj => (mem_filter.mp hj).2
  have hsub : ({j ∈ S | parB p k - (y - 2*η)/√(parEll p k) ≤ initialScore k S ω j} : Finset (Fin p)) ⊆
      (A' ∩ S) ∪ T := by
    intro j hj
    obtain ⟨hjS, hjW⟩ := mem_filter.mp hj
    by_cases hjA : j ∈ A
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_screeningStep.mpr (Or.inl hjA), hjS⟩)
    by_cases hjD : η / √(parEll p k) < |scoreDrift k S A ω j|
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hjS, ?_⟩, hjD⟩)
      exact fun h => hjA (mem_inter.mp h).1
    · refine mem_union_left _ (mem_inter.mpr ⟨mem_screeningStep.mpr (Or.inr ⟨hr, mem_univ _, hjA, ?_⟩), hjS⟩)
      have h1 := (abs_le.mp (not_lt.mp hjD)).1
      unfold scoreDrift at h1
      have h2 : (y - 2*η)/√(parEll p k) = (y - η)/√(parEll p k) - η/√(parEll p k) := by ring
      rw [h2] at hjW
      have h3 : parT p k * ‖screeningResidual ω.1 (observation S ω) A‖ / √((n:ℝ)*k) ≤
          columnScore ω.1 (screeningResidual ω.1 (observation S ω) A) j / √((n:ℝ)*k) := by linarith
      exact (div_le_div_iff_of_pos_right hnk).mp h3
  have hcard : tailCount k S ω (y - 2*η) ≤ (A' ∩ S).card + T.card := by
    unfold tailCount
    exact (card_le_card hsub).trans (card_union_le _ _)
  have h : (tailCount k S ω (y - 2*η) : ℝ) ≤ (A' ∩ S).card + T.card := by exact_mod_cast hcard
  linarith

/-- The residual written as `X 1_{S\B} - X 1_F + z`. -/
theorem residual_split (S A : Finset (Fin p)) (ω : Sample n p) :
    screeningResidual ω.1 (observation S ω) A =
      designApply ω.1 (regressionIndicator (S \ A)) - designApply ω.1 (regressionIndicator (A \ S)) + ω.2 := by
  have h1 : regressionIndicator S - regressionIndicator A =
      regressionIndicator (S \ A) - regressionIndicator (A \ S) := by
    funext j
    simp only [Pi.sub_apply, regressionIndicator, mem_sdiff]
    by_cases h2 : j ∈ S <;> by_cases h3 : j ∈ A <;> simp [h2, h3]
  rw [screeningResidual_eq, ← designApply_sub, ← h1, designApply_sub]
  unfold observation
  abel

/-- Norm bounds for the three parts of the residual on the event of Lemma 1. -/
theorem residual_parts {k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) {σ δ δ' : ℝ} {S A : Finset (Fin p)}
    (hS : S.card = k) {ω : Sample n p} (hω : ω ∈ GramEvent k σ S)
    (hδ : gramDelta n k k ≤ δ) (hδ' : gramDelta n k p ≤ δ') (hFk : (A \ S).card ≤ k) :
    (1-δ) * n * ((S \ A).card : ℝ) ≤ ‖designApply ω.1 (regressionIndicator (S \ A))‖^2 ∧
    ‖designApply ω.1 (regressionIndicator (S \ A))‖^2 ≤ (1+δ) * n * ((S \ A).card : ℝ) ∧
    ‖designApply ω.1 (regressionIndicator (A \ S))‖^2 ≤ (1+δ') * n * ((A \ S).card : ℝ) ∧
    ‖ω.2‖ ≤ 2*σ*√n := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hG := (hω.1 k hk le_rfl S (Subset.refl S) hS.le).trans hδ
  have hG' := (hω.2.1 k hk le_rfl (A \ S) hFk).trans hδ'
  have hs := regressionIndicator_support (sdiff_subset (s := S) (t := A))
  have hs' := regressionIndicator_support (Subset.refl (A \ S))
  have h1 := norm_designApply_ge hn hG hs
  have h2 := norm_designApply_le hn hG hs
  have h3 := norm_designApply_le hn hG' hs'
  rw [vecNorm_indicator, sq_sqrt (Nat.cast_nonneg _)] at h1 h2 h3
  exact ⟨h1, h2, h3, (div_le_iff₀ (sqrt_pos.mpr hnR)).mp hω.2.2.1⟩

/-- If the residual vanishes then few true coordinates are missing. -/
theorem zero_residual_missed {k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {S A : Finset (Fin p)} (hS : S.card = k) {ω : Sample n p} (hω : ω ∈ GramEvent k σ S)
    (hδ : gramDelta n k k ≤ 1/2) (hδ' : gramDelta n k p ≤ 100) (hFk : (A \ S).card ≤ k)
    (hr : screeningResidual ω.1 (observation S ω) A = 0) :
    ((S \ A).card : ℝ) ≤ 404 * ((A \ S).card : ℝ) + 16 := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, -, h3, h4⟩ := residual_parts hk hn hS hω hδ hδ' hFk
  rw [residual_split] at hr
  have h5 : designApply ω.1 (regressionIndicator (S \ A)) =
      designApply ω.1 (regressionIndicator (A \ S)) - ω.2 := by
    rw [← sub_eq_zero]; rw [← hr]; abel
  have h6 : ‖designApply ω.1 (regressionIndicator (S \ A))‖ ≤
      ‖designApply ω.1 (regressionIndicator (A \ S))‖ + ‖ω.2‖ := by rw [h5]; exact norm_sub_le _ _
  have h7 : ‖ω.2‖^2 ≤ 4*n := by
    have h8 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    have h9 : (2*σ*√n)^2 = 4*σ^2*n := by rw [mul_pow, sq_sqrt hnR.le]; ring
    rw [h9] at h8
    have h10 : σ^2 ≤ 1 := by nlinarith
    nlinarith
  have h11 := pow_le_pow_left₀ (norm_nonneg _) h6 2
  have h12 := add_sq_le (a := ‖designApply ω.1 (regressionIndicator (A \ S))‖) (b := ‖ω.2‖)
  have h13 : (1/2 : ℝ) * n * ((S \ A).card : ℝ) ≤ (202 * ((A \ S).card : ℝ) + 8) * n := by nlinarith
  have h14 : (n:ℝ) * ((S \ A).card : ℝ) ≤ n * (404 * ((A \ S).card : ℝ) + 16) := by nlinarith
  exact le_of_mul_le_mul_left h14 hnR

/-- Upper bound of the normalized residual, `√((1+δ)(1-m/k)) ≤ 1 + δ/2 - m/(2k)`. -/
theorem residual_upper {k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) {σ δ δ' : ℝ} (hδ0 : 0 ≤ δ)
    {S A : Finset (Fin p)} (hS : S.card = k) {ω : Sample n p} (hω : ω ∈ GramEvent k σ S)
    (hδ : gramDelta n k k ≤ δ) (hδ' : gramDelta n k p ≤ δ') (hFk : (A \ S).card ≤ k) :
    ‖screeningResidual ω.1 (observation S ω) A‖ / √((n:ℝ)*k) ≤
      1 + δ/2 - ((A ∩ S).card : ℝ)/(2*k) + √((1+δ') * (((A \ S).card : ℝ)/k)) + 2*σ/√(k:ℝ) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hN : 0 < √((n:ℝ)*k) := sqrt_pos.mpr (by positivity)
  obtain ⟨-, h2, h3, h4⟩ := residual_parts hk hn hS hω hδ hδ' hFk
  have hm : ((S \ A).card : ℝ) = k - ((A ∩ S).card : ℝ) := by
    have h := card_sdiff_add_card_inter S A
    rw [hS, inter_comm] at h
    rw [eq_sub_iff_add_eq]; exact_mod_cast h
  have hm0 : 0 ≤ (k:ℝ) - ((A ∩ S).card : ℝ) := by rw [← hm]; exact Nat.cast_nonneg _
  rw [hm] at h2
  have e1 : ‖designApply ω.1 (regressionIndicator (S \ A))‖ / √((n:ℝ)*k) ≤
      1 + δ/2 - ((A ∩ S).card : ℝ)/(2*k) := by
    have hq : 0 ≤ 1 - ((A ∩ S).card : ℝ)/k := by
      rw [sub_nonneg, div_le_one hkR]; linarith
    have h5 : ‖designApply ω.1 (regressionIndicator (S \ A))‖ / √((n:ℝ)*k) ≤
        √((1+δ) * (1 - ((A ∩ S).card : ℝ)/k)) := by
      refine le_sqrt_of_sq_le ?_
      rw [div_pow, sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
      refine h2.trans (le_of_eq ?_)
      field_simp
    refine h5.trans (sqrt_le_iff.mpr ⟨?_, ?_⟩)
    · have h6 : ((A ∩ S).card : ℝ)/(2*k) = ((A ∩ S).card : ℝ)/k/2 := by ring
      rw [h6]; linarith
    · have h6 : ((A ∩ S).card : ℝ)/(2*k) = ((A ∩ S).card : ℝ)/k/2 := by ring
      rw [h6]
      nlinarith [sq_nonneg (δ + ((A ∩ S).card : ℝ)/k)]
  have e2 : ‖designApply ω.1 (regressionIndicator (A \ S))‖ / √((n:ℝ)*k) ≤
      √((1+δ') * (((A \ S).card : ℝ)/k)) := by
    refine le_sqrt_of_sq_le ?_
    rw [div_pow, sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    refine h3.trans (le_of_eq ?_)
    field_simp
  have e3 : ‖ω.2‖ / √((n:ℝ)*k) ≤ 2*σ/√(k:ℝ) := by
    rw [sqrt_mul hnR.le, div_le_div_iff₀ (by positivity) (sqrt_pos.mpr hkR)]
    calc _ ≤ (2*σ*√n) * √(k:ℝ) := by gcongr
      _ = _ := by ring
  rw [residual_split]
  calc _ ≤ (‖designApply ω.1 (regressionIndicator (S \ A))‖ +
        ‖designApply ω.1 (regressionIndicator (A \ S))‖ + ‖ω.2‖) / √((n:ℝ)*k) :=
        div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) hN.le
    _ = _ := by rw [add_div, add_div]
    _ ≤ _ := add_le_add (add_le_add e1 e2) e3

/-- Bulk capture: if the signal level exceeds the cutoff by `g`, at most `(W/g)²` true coordinates are
missed, where `W` bounds the interference. The screening level `t` is arbitrary. -/
theorem bulk_capture {k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) {t σ g W : ℝ} (hσ0 : 0 ≤ σ) (hg : 0 < g)
    {S A : Finset (Fin p)} (hS : S.card = k) {ω : Sample n p} (hω : ω ∈ GramEvent k σ S)
    (hFB : (A \ S).card ≤ (A ∩ S).card) (hr : screeningResidual ω.1 (observation S ω) A ≠ 0)
    (hgap : g ≤ parMu n k - t * (‖screeningResidual ω.1 (observation S ω) A‖ / √((n:ℝ)*k)))
    (hW : parMu n k * (gramDelta n k k * √(k:ℝ) + gramDelta n k p * √((A \ S).card : ℝ) +
      2*σ*√(1 + gramDelta n k p)) ≤ W) :
    ((S \ screeningStep ω.1 (observation S ω) (t) univ A).card : ℝ) ≤ (W/g)^2 := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hN : 0 < √((n:ℝ)*k) := sqrt_pos.mpr (by positivity)
  set E := S \ screeningStep ω.1 (observation S ω) (t) univ A with hE
  set r := screeningResidual ω.1 (observation S ω) A with hrdef
  have hES : E ⊆ S := sdiff_subset
  have hEA : E ⊆ S \ A := fun j hj => by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨h1, fun h => h2 (mem_screeningStep.mpr (Or.inl h))⟩
  have hBk : (A ∩ S).card ≤ k := by rw [← hS]; exact card_le_card inter_subset_right
  have hEF : Disjoint E (A \ S) := disjoint_left.mpr fun j h1 h2 => (mem_sdiff.mp h2).2 (hES h1)
  have hU : (E ∪ (A \ S)).card ≤ k := by
    have h1 := card_sdiff_add_card_inter S A
    rw [hS, inter_comm] at h1
    have h2 := card_le_card hEA
    exact (card_union_le _ _).trans (by omega)
  have hG := hω.1 k hk le_rfl S (Subset.refl S) hS.le
  have hG' := hω.2.1 k hk le_rfl _ hU
  have hz : ‖ω.2‖ ≤ 2*σ*√n := (div_le_iff₀ (sqrt_pos.mpr hnR)).mp hω.2.2.1
  set δ := gramDelta n k k
  set δ' := gramDelta n k p
  have hδ0 : 0 ≤ δ := gramDelta_nonneg _ _ _
  have hδ0' : 0 ≤ δ' := gramDelta_nonneg _ _ _
  set v := regressionIndicator E with hv
  have hvS := regressionIndicator_support hES
  have hvU := regressionIndicator_support (subset_union_left (s₁ := E) (s₂ := A \ S))
  have hve := regressionIndicator_support (Subset.refl E)
  obtain ⟨q, hq⟩ : ∃ q, q = √(E.card : ℝ) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq2 : (E.card : ℝ) = q^2 := by rw [hq, sq_sqrt (Nat.cast_nonneg _)]
  -- the three interference terms
  have b1 := (abs_le.mp (gram_form_le hG hvS (regressionIndicator_support (sdiff_subset (s := S) (t := A))))).1
  have hdot : v ⬝ᵥ regressionIndicator (S \ A) = (E.card : ℝ) := by
    rw [dotProduct_comm]; exact regressionIndicator_dot hEA
  rw [hdot, vecNorm_indicator, vecNorm_indicator, ← hq, hq2] at b1
  have hSAk : √((S \ A).card : ℝ) ≤ √(k:ℝ) := by
    refine sqrt_le_sqrt ?_
    rw [← hS]; exact_mod_cast card_le_card sdiff_subset
  have b2 := (abs_le.mp (gram_form_le hG' hvU
    (regressionIndicator_support (subset_union_right (s₁ := E) (s₂ := A \ S))))).2
  rw [regressionIndicator_dot_disjoint hEF.symm v hve, sub_zero, vecNorm_indicator, vecNorm_indicator,
    ← hq] at b2
  have b3 : -(q * (2*σ*√(1+δ'))) ≤ ⟪designApply ω.1 v, ω.2⟫ / n := by
    have h1 : ‖designApply ω.1 v‖ ≤ √(1+δ') * √n * q := by
      rw [← sqrt_mul (by linarith), hq, ← sqrt_mul (by positivity)]
      refine le_sqrt_of_sq_le ((norm_designApply_le hn hG' hvU).trans (le_of_eq ?_))
      rw [vecNorm_indicator, sq_sqrt (Nat.cast_nonneg _)]
    have h2 : |⟪designApply ω.1 v, ω.2⟫| ≤ (√(1+δ') * √n * q) * (2*σ*√n) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 hz (norm_nonneg _) (by positivity))
    have h3 : (√(1+δ') * √n * q) * (2*σ*√n) = q * (2*σ*√(1+δ')) * n := by
      calc _ = q * (2*σ*√(1+δ')) * (√n*√n) := by ring
        _ = _ := by rw [mul_self_sqrt hnR.le]
    rw [h3] at h2
    rw [le_div_iff₀ hnR]
    linarith [(abs_le.mp h2).1]
  -- the missed coordinates fail the test
  have hfail : ⟪designApply ω.1 v, r⟫ ≤ (E.card : ℝ) * (t * ‖r‖) := by
    rw [← sum_mul_columnScore, ← sum_subset (subset_univ E) fun j _ hj => by
      rw [show v j = 0 from hve j hj, zero_mul]]
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj => ?_
    have h1 : v j = 1 := by simp [hv, regressionIndicator, hj]
    rw [h1, one_mul]
    by_contra hcon
    push Not at hcon
    have h2 := mem_sdiff.mp hj
    have h3 := (mem_sdiff.mp (hEA hj)).2
    exact h2.2 (mem_screeningStep.mpr (Or.inr ⟨hr, mem_univ _, h3, hcon.le⟩))
  have hinner : ⟪designApply ω.1 v, r⟫ / n =
      ⟪designApply ω.1 v, designApply ω.1 (regressionIndicator (S \ A))⟫ / n -
      ⟪designApply ω.1 v, designApply ω.1 (regressionIndicator (A \ S))⟫ / n +
      ⟪designApply ω.1 v, ω.2⟫ / n := by
    rw [hrdef, residual_split, inner_add_right, inner_sub_right]; ring
  have hlow : q^2 - q * (δ*√(k:ℝ) + δ'*√((A \ S).card : ℝ) + 2*σ*√(1+δ')) ≤
      ⟪designApply ω.1 v, r⟫ / n := by
    rw [hinner]
    have h1 : δ * q * √((S \ A).card : ℝ) ≤ δ * q * √(k:ℝ) := by gcongr
    linarith
  have hhigh : ⟪designApply ω.1 v, r⟫ / n ≤ q^2 * (t * ‖r‖) / n := by
    rw [← hq2]; exact div_le_div_of_nonneg_right hfail hnR.le
  have hμn : parMu n k * √((n:ℝ)*k) = n := by
    unfold parMu
    rw [← sqrt_mul (by positivity), show (n:ℝ)/k*(n*k) = n^2 by field_simp, sqrt_sq hnR.le]
  have hμ0 : 0 < parMu n k := by unfold parMu; positivity
  have hkey : q^2 * g ≤ q * W := by
    have h1 := hlow.trans hhigh
    have h2 := mul_le_mul_of_nonneg_left h1 hμ0.le
    have h3 : parMu n k * (q^2 * (t * ‖r‖) / n) = q^2 * (t * (‖r‖ / √((n:ℝ)*k))) := by
      have h6 : parMu n k / n = 1/√((n:ℝ)*k) := by
        rw [div_eq_div_iff hnR.ne' hN.ne', hμn, one_mul]
      calc _ = q^2 * (t * ‖r‖) * (parMu n k / n) := by ring
        _ = _ := by rw [h6]; ring
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_left hW hq0
    have h5 := mul_le_mul_of_nonneg_left hgap (sq_nonneg q)
    nlinarith
  have hqg : q * g ≤ W := by
    rcases hq0.eq_or_lt with h0 | h0
    · have hW0 : 0 ≤ W := le_trans (mul_nonneg hμ0.le (add_nonneg (add_nonneg
        (mul_nonneg hδ0 (sqrt_nonneg _)) (mul_nonneg hδ0' (sqrt_nonneg _)))
        (mul_nonneg (mul_nonneg two_pos.le hσ0) (sqrt_nonneg _)))) hW
      rw [← h0, zero_mul]; exact hW0
    · have h1 : q * (q * g) ≤ q * W := by linarith
      exact le_of_mul_le_mul_left h1 h0
  rw [hq2]
  exact pow_le_pow_left₀ hq0 ((le_div_iff₀ hg).mpr hqg) 2

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
