import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryChartRealization

/-! The uniform split gives a strictly feasible point for every labeled partition. -/

open Finset Matrix Set

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

variable {N r : ℕ} {blk : Fin N → Fin r}

def chartUniformTotal (ε : ℝ) (B : Finset (Fin r)) : ℝ :=
  1 / (1 + ((B.card : ℝ) - 1) * ε)

def chartBase (ε : ℝ) : ChartParameters blk
  | .inl _ => 2
  | .inr (.inl _) => ε
  | .inr (.inr ⟨_,T,B,_⟩) => chartUniformTotal ε B.val / T.val.card

private theorem chartUniformTotal_pos {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (B : Finset (Fin r)) : 0 < chartUniformTotal ε B := by
  refine one_div_pos.mpr ?_
  nlinarith only [mul_nonneg (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card) hε0, hε1]

private theorem chartBase_mulVec (ε : ℝ) (B : Finset (Fin r)) (v : B → ℝ) (i : B) :
    (chartPrincipal (chartBase (blk := blk) ε) B).mulVec v i =
      (1-ε) * v i + ε * ∑ j : B, v j := by
  have he (j : B) : chartPrincipal (chartBase (blk := blk) ε) B i j * v j =
      (if i = j then (1-ε)*v j else 0) + ε*v j := by
    by_cases h : i = j
    · subst j
      simp [chartPrincipal, chartCoupling] <;> ring
    · have h' : i.val ≠ j.val := fun e => h (Subtype.ext e)
      simp [chartPrincipal, chartCoupling, chartBase, h, h']
  change ∑ j, chartPrincipal (chartBase (blk := blk) ε) B i j * v j = _
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

theorem chartBase_regular {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    chartBase (blk := blk) ε ∈ chartParamRegular := by
  refine ⟨fun _ => by norm_num [chartDiagonal, chartBase], ?_⟩
  intro B
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w h
  have he (i : B) : (1-ε) * (v i-w i) = ε * ((∑ j, w j) - ∑ j, v j) := by
    have hi := congrFun h i
    rw [chartBase_mulVec, chartBase_mulVec] at hi
    linarith
  have hsum : (∑ i : B, (1-ε) * (v i - w i)) =
      ∑ _i : B, ε * ((∑ j : B, w j) - ∑ j : B, v j) :=
    Finset.sum_congr rfl fun i _ => he i
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_coe] at hsum
  have hsum_eq : (∑ j, w j) = ∑ j, v j := by
    have hfac : (1 - ε + ↑B.card * ε) * ((∑ j, w j) - ∑ j, v j) = 0 := by
      linear_combination -hsum
    have hpos : 0 < 1 - ε + ↑B.card * ε :=
      add_pos_of_pos_of_nonneg (sub_pos.mpr hε1) (mul_nonneg (Nat.cast_nonneg _) hε0)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpos.ne')
  funext i
  have hi := he i
  rw [hsum_eq, sub_self, mul_zero] at hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (sub_pos.mpr hε1).ne')

theorem chartBase_total {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (B : Finset (Fin r)) (m : B) :
    chartBlockTotal (chartBase (blk := blk) ε) B m = chartUniformTotal ε B := by
  let M := chartPrincipal (chartBase (blk := blk) ε) B
  have hdet : M.det ≠ 0 := (chartBase_regular (blk := blk) hε0 hε1).2 B
  have he : M.mulVec (fun _ => chartUniformTotal ε B) = fun _ => 1 := by
    funext i
    rw [chartBase_mulVec, sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
    unfold chartUniformTotal
    have hn : 0 < 1 + ((B.card : ℝ) - 1) * ε := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card) hε0,hε1]
    have hcoeff : 1 - ε + ε * (B.card : ℝ) = 1 + ((B.card : ℝ) - 1) * ε := by
      ring
    rw [← mul_assoc, ← add_mul, hcoeff, mul_div_cancel₀ _ hn.ne']
  exact congrFun ((mulVec_injective_of_det_ne_zero hdet)
    ((chartBlockTotal_solves (chartBase (blk := blk) ε) B hdet).trans he.symm)) m

theorem chartBase_weight {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {m : Fin r}
    (T : ChartBlockSubset blk m) (B : ChartActiveSet m) {i : Fin N} (hi : i ∈ T.val) :
    chartWeight (chartBase (blk := blk) ε) T B i = chartUniformTotal ε B.val / T.val.card := by
  by_cases hf : i ∈ T.val.erase (T.val.min' T.property.1)
  · simp [chartWeight, hf, chartFreeWeight, chartBase]
  · rw [chartWeight, dite_eq_right hf, chartBase_total hε0 hε1]
    have hcard : Fintype.card (ChartFreeUser T) = T.val.card - 1 := by
      change Fintype.card ↥(T.val.erase (T.val.min' T.property.1)) = _
      rw [Fintype.card_coe, card_erase_of_mem (min'_mem T.val T.property.1)]
    simp only [chartFreeWeight, chartBase, sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
    have ht : 1 ≤ T.val.card := one_le_card.mpr ⟨i,hi⟩
    rw [Nat.cast_sub ht, Nat.cast_one]
    have hn : (T.val.card : ℝ) ≠ 0 := by exact_mod_cast (show T.val.card ≠ 0 by omega)
    field_simp [hn]
    <;> ring

theorem chartBase_marginal {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S) :
    chartMarginal (chartBase (blk := blk) ε) S i =
      chartUniformTotal ε (S.image blk) / ((S.filter fun j => blk j = blk i).card : ℝ) / 2 := by
  have hiT : i ∈ (chartBlockSlice (blk := blk) S i hi).val := by
    change i ∈ S.filter (fun j => blk j = blk i)
    exact mem_filter.mpr ⟨hi,rfl⟩
  simp only [chartMarginal, dite_eq_left hi, chartDiagonal, chartBase]
  rw [chartBase_weight hε0 hε1 (chartBlockSlice S i hi) (chartBlocks S i hi) hiT] <;> rfl

theorem chartBase_mono_and_strict {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {S S' : Finset (Fin N)} (hSS' : S ⊆ S') {i : Fin N} (hi : i ∈ S) :
    chartMarginal (chartBase (blk := blk) ε) S' i ≤ chartMarginal (chartBase (blk := blk) ε) S i ∧
    ((S.filter (fun j => blk j = blk i) ≠ S'.filter (fun j => blk j = blk i) ∨
      S.image blk ≠ S'.image blk) →
      chartMarginal (chartBase (blk := blk) ε) S' i < chartMarginal (chartBase (blk := blk) ε) S i) := by
  let T := S.filter (fun j => blk j = blk i)
  let T' := S'.filter (fun j => blk j = blk i)
  let B := S.image blk
  let B' := S'.image blk
  let a : ℝ := T.card
  let a' : ℝ := T'.card
  let b := 1 + ((B.card : ℝ)-1)*ε
  let b' := 1 + ((B'.card : ℝ)-1)*ε
  have hiT : i ∈ T := Finset.mem_filter.mpr ⟨hi,rfl⟩
  have ha : 0 < a := by
    change 0 < (T.card : ℝ)
    exact_mod_cast (Finset.card_pos.mpr ⟨i,hiT⟩ : 0 < T.card)
  have hsub : T ⊆ T' := filter_subset_filter _ hSS'
  have hBsub : B ⊆ B' := image_subset_image hSS'
  have haa : a ≤ a' := by
    change (T.card : ℝ) ≤ T'.card
    exact_mod_cast Finset.card_le_card hsub
  have hbb : b ≤ b' := by
    dsimp only [b,b']
    have h : (B.card : ℝ) ≤ B'.card := by exact_mod_cast Finset.card_le_card hBsub
    gcongr
  have hb : 0 < b := by
    dsimp only [b]
    nlinarith only [mul_nonneg (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card) hε0.le,hε1]
  have ha' := ha.trans_le haa
  have hb' := hb.trans_le hbb
  have he : chartMarginal (chartBase (blk := blk) ε) S i = 1 / (2*a*b) := by
    rw [chartBase_marginal hε0.le hε1 hi]
    change (1/b)/a/2 = _
    rw [div_div, div_div]
    congr 1
    ring
  have he' : chartMarginal (chartBase (blk := blk) ε) S' i = 1 / (2*a'*b') := by
    rw [chartBase_marginal hε0.le hε1 (hSS' hi)]
    change (1/b')/a'/2 = _
    rw [div_div, div_div]
    congr 1
    ring
  rw [he, he']
  have H : 0 < 2*a*b := by positivity
  refine ⟨one_div_le_one_div_of_le H (by gcongr), ?_⟩
  intro hc
  apply one_div_lt_one_div_of_lt H
  rcases hc with hT | hB
  · have hlt : a < a' := by
      change (T.card : ℝ) < T'.card
      exact_mod_cast Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hT⟩)
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt (by norm_num)) hb).trans_le
      (mul_le_mul_of_nonneg_left hbb (by positivity))
  · have hlt : (B.card : ℝ) < B'.card := by
      exact_mod_cast Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBsub,hB⟩)
    have hlt' : b < b' := by
      dsimp only [b,b']
      gcongr
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haa (by norm_num)) hb.le).trans_lt
      (mul_lt_mul_of_pos_left hlt' (by positivity))

theorem chartBase_positive_and_lt_one {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S) :
    0 < chartMarginal (chartBase (blk := blk) ε) S i ∧
      chartMarginal (chartBase (blk := blk) ε) S i < 1 := by
  have hiT : i ∈ S.filter (fun j => blk j = blk i) := mem_filter.mpr ⟨hi,rfl⟩
  have ha : (1 : ℝ) ≤ (S.filter fun j => blk j = blk i).card := by
    exact_mod_cast Finset.one_le_card.mpr ⟨i,hiT⟩
  have hB : (1 : ℝ) ≤ (S.image blk).card := by
    exact_mod_cast Finset.one_le_card.mpr ⟨blk i,Finset.mem_image_of_mem blk hi⟩
  have hb : chartUniformTotal ε (S.image blk) ≤ 1 :=
    (div_le_one (by positivity [sub_nonneg.mpr hB] :
      0 < 1+((S.image blk).card-1 : ℝ)*ε)).2
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hB) hε0))
  rw [chartBase_marginal hε0 hε1 hi]
  refine ⟨by positivity [chartUniformTotal_pos hε0 hε1 (S.image blk)], ?_⟩
  have hc : chartUniformTotal ε (S.image blk) / ((S.filter fun j => blk j = blk i).card : ℝ) ≤ 1 :=
    (div_le_one (zero_lt_one.trans_le ha)).2 (hb.trans ha)
  linarith

theorem chartBase_inactive_lt {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (S : Finset (Fin N)) {m : Fin r} (hm : m ∉ S.image blk) :
    chartPlane (chartBase (blk := blk) ε) S m < 1 := by
  rw [chartPlane_group (chartBase_regular hε0 hε1)]
  have he (b : S.image blk) : chartCoupling (chartBase (blk := blk) ε) m b.val = ε := by
    have hn : m ≠ b.val := fun h => hm (h.symm ▸ b.property)
    simp [chartCoupling, hn, chartBase]
  simp only [he, chartBase_total hε0 hε1, sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_coe]
  unfold chartUniformTotal
  have hden : 0 < 1 + (((S.image blk).card : ℝ)-1)*ε := by
    exact (one_div_pos.mp (chartUniformTotal_pos hε0 hε1 (S.image blk)))
  rw [← mul_assoc, mul_one_div]
  exact (div_lt_one hden).mpr (by linarith)

theorem chartBase_feasible {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ChartFeasible (chartBase (blk := blk) ε) where
  regular := chartBase_regular hε0.le hε1
  coupling_nonneg := by
    intro m n
    by_cases h : m = n <;> simp [chartCoupling, chartBase, h, hε0.le]
  coupling_lt_one := by
    intro m n h
    simpa [chartCoupling, chartBase, h] using hε1
  positive := fun _ _ hi => (chartBase_positive_and_lt_one hε0.le hε1 hi).1
  le_one := fun _ _ hi => (chartBase_positive_and_lt_one hε0.le hε1 hi).2.le
  monotone := fun _ _ hsub _ hi => (chartBase_mono_and_strict hε0 hε1 hsub hi).1
  inactive_le := fun S _ h => (chartBase_inactive_lt hε0.le hε1 S h).le

open Lean Elab Command in
run_cmd do
  for n in [``chartBase_regular, ``chartBase_total, ``chartBase_weight, ``chartBase_marginal,
      ``chartBase_mono_and_strict, ``chartBase_inactive_lt, ``chartBase_feasible] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
