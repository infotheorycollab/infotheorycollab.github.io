import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryChartSmooth
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryStratumPolynomials

/-! Reconstruction of an actual block stratum from the normalized chart weights. -/

open Finset Matrix Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

variable {N r : ℕ} {blk : Fin N → Fin r}

def chartPlane (θ : ChartParameters blk) (S : Finset (Fin N)) (m : Fin r) : ℝ :=
  ∑ i ∈ S, chartCoupling θ m (blk i) * (chartDiagonal θ i * chartMarginal θ S i)

private theorem chart_slice_nonempty {S : Finset (Fin N)} {m : Fin r} (hm : m ∈ S.image blk) :
    (S.filter (fun i => blk i = m)).Nonempty := by
  obtain ⟨i, hi, him⟩ := mem_image.mp hm
  exact ⟨i, mem_filter.mpr ⟨hi,him⟩⟩

private def chartSliceAt (S : Finset (Fin N)) {m : Fin r} (hm : m ∈ S.image blk) :
    ChartBlockSubset blk m :=
  ⟨S.filter (fun i => blk i = m), chart_slice_nonempty hm, fun _ hi => (mem_filter.mp hi).2⟩

theorem chart_marginal_block_sum {θ : ChartParameters blk} (hθ : θ ∈ chartParamRegular)
    (S : Finset (Fin N)) {m : Fin r} (hm : m ∈ S.image blk) :
    ∑ i ∈ S.filter (fun i => blk i = m), chartDiagonal θ i * chartMarginal θ S i =
      chartBlockTotal θ (S.image blk) ⟨m,hm⟩ := by
  have he : ∑ i ∈ S.filter (fun i => blk i = m), chartDiagonal θ i * chartMarginal θ S i =
      ∑ i ∈ (chartSliceAt S hm).val, chartWeight θ (chartSliceAt S hm) ⟨S.image blk,hm⟩ i := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨hiS, him⟩ := mem_filter.mp hi
    subst m
    simp only [chartMarginal, dite_eq_left hiS]
    rw [mul_div_cancel₀ _ (hθ.1 i)]
    rfl
  rw [he, chartWeight_sum]

theorem chartPlane_group {θ : ChartParameters blk} (hθ : θ ∈ chartParamRegular)
    (S : Finset (Fin N)) (m : Fin r) :
    chartPlane θ S m =
      ∑ b : S.image blk, chartCoupling θ m b.val * chartBlockTotal θ (S.image blk) b := by
  unfold chartPlane
  rw [← sum_fiberwise_of_maps_to (t := S.image blk) (g := blk)
    (fun i hi => mem_image_of_mem blk hi)]
  rw [← Finset.sum_attach]
  apply sum_congr rfl
  intro ⟨b,hb⟩ _
  have he : ∑ i ∈ S.filter (fun i => blk i = b),
        chartCoupling θ m (blk i) * (chartDiagonal θ i * chartMarginal θ S i) =
      ∑ i ∈ S.filter (fun i => blk i = b),
        chartCoupling θ m b * (chartDiagonal θ i * chartMarginal θ S i) :=
    sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [he, ← mul_sum, chart_marginal_block_sum hθ S hb]

theorem chartPlane_active {θ : ChartParameters blk} (hθ : θ ∈ chartParamRegular)
    (S : Finset (Fin N)) {m : Fin r} (hm : m ∈ S.image blk) :
    chartPlane θ S m = 1 := by
  rw [chartPlane_group hθ]
  exact congrFun (chartBlockTotal_solves θ (S.image blk) (hθ.2 _)) ⟨m,hm⟩

theorem chart_diagonal_mul_singleton {θ : ChartParameters blk} (hθ : θ ∈ chartParamRegular)
    (i : Fin N) : chartDiagonal θ i * chartMarginal θ {i} i = 1 := by
  have he := chartPlane_active hθ {i} (mem_image_of_mem blk (mem_singleton_self i))
  simpa [chartPlane, chartCoupling] using he

/-- The exact feasible region in chart coordinates. The plane equalities on
active blocks are already enforced by the Cramer totals. -/
structure ChartFeasible (θ : ChartParameters blk) : Prop where
  regular : θ ∈ chartParamRegular
  coupling_nonneg : ∀ m n, 0 ≤ chartCoupling θ m n
  coupling_lt_one : ∀ {m n}, m ≠ n → chartCoupling θ m n < 1
  positive : ∀ S i, i ∈ S → 0 < chartMarginal θ S i
  le_one : ∀ S i, i ∈ S → chartMarginal θ S i ≤ 1
  monotone : ∀ S S', S ⊆ S' → ∀ i ∈ S, chartMarginal θ S' i ≤ chartMarginal θ S i
  inactive_le : ∀ S m, m ∉ S.image blk → chartPlane θ S m ≤ 1

def chartProfile {θ : ChartParameters blk} (h : ChartFeasible θ) : MarginalProfile N where
  q := chartMarginal θ
  pos := h.positive
  le_one := h.le_one
  mono := fun {S S'} => h.monotone S S'
  zero_of_not_mem := fun S i hi => by simp [chartMarginal, hi]

theorem chartProfile_diagonal {θ : ChartParameters blk} (h : ChartFeasible θ) (i : Fin N) :
    (chartProfile h).aMat i i = chartDiagonal θ i := by
  rw [(chartProfile h).aMat_diag]
  exact (div_eq_iff (h.positive {i} i (by simp)).ne').mpr (chart_diagonal_mul_singleton h.regular i).symm

theorem chartProfile_aMat {θ : ChartParameters blk} (h : ChartFeasible θ) (i j : Fin N) :
    (chartProfile h).aMat i j = chartCoupling θ (blk i) (blk j) * chartDiagonal θ j := by
  by_cases hij : i = j
  · subst j
    simp [chartProfile_diagonal h, chartCoupling]
  have he := chartPlane_active h.regular {i,j} (mem_image_of_mem blk (show i ∈ {i,j} by simp))
  have hdiag : chartCoupling θ (blk i) (blk i) = 1 := by
    simp [chartCoupling]
  simp only [chartPlane, sum_pair hij, hdiag, one_mul] at he
  rw [(chartProfile h).aMat_offdiag hij]
  change (chartMarginal θ {i} i - chartMarginal θ {i,j} i) /
    (chartMarginal θ {i} i * chartMarginal θ {i,j} j) = _
  apply (div_eq_iff (mul_pos (h.positive {i} i (by simp)) (h.positive {i,j} j (by simp))).ne').mpr
  have hd := chart_diagonal_mul_singleton h.regular i
  linear_combination - (chartMarginal θ {i} i) * he + chartMarginal θ {i,j} i * hd

theorem chartProfile_planes {θ : ChartParameters blk} (h : ChartFeasible θ)
    (S : Finset (Fin N)) (i : Fin N) :
    (chartProfile h).L i ((chartProfile h).vertex S) = chartPlane θ S (blk i) := by
  rw [(chartProfile h).L_vertex, chartPlane]
  apply sum_congr rfl
  intro j _
  rw [chartProfile_aMat h]
  change chartCoupling θ (blk i) (blk j) * chartDiagonal θ j * chartMarginal θ S j = _
  rw [mul_assoc]

theorem chartWrite_mem_stratum {θ : ChartParameters blk} (h : ChartFeasible θ) :
    chartWrite θ ∈ profileBlockStratum blk := by
  refine ⟨chartProfile h, ?_, ?_, ?_, rfl⟩
  · intro S i hi
    rw [chartProfile_planes h]
    exact chartPlane_active h.regular S (mem_image_of_mem blk hi)
  · intro S i _
    rw [chartProfile_planes h]
    by_cases hi : blk i ∈ S.image blk
    · exact (chartPlane_active h.regular S hi).le
    · exact h.inactive_le S _ hi
  · intro i j
    by_cases hij : i = j
    · subst j; simp
    have he : (chartProfile h).L i ((chartProfile h).vertex {j}) = chartCoupling θ (blk i) (blk j) := by
      rw [chartProfile_planes h, chartPlane, sum_singleton, chart_diagonal_mul_singleton h.regular, mul_one]
    rw [or_iff_right hij, ← (chartProfile h).L_singleton_other_eq_one_iff hij, he]
    constructor
    · intro hC
      by_contra hn
      exact (h.coupling_lt_one hn).ne hC
    · intro hblk
      simp [chartCoupling, hblk]

open Lean Elab Command in
run_cmd do
  for n in [``chart_marginal_block_sum, ``chartPlane_group, ``chartPlane_active,
      ``chartProfile_aMat, ``chartWrite_mem_stratum] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
