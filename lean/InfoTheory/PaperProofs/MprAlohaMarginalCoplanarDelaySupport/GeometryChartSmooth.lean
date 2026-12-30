import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryChartCoordinates

/-! The forward chart and recovery of its coordinates are smooth wherever
their displayed denominators are nonzero. -/

open Finset Matrix Set

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

abbrev ChartProfileCoordinate (N : ℕ) := {p : Finset (Fin N) × Fin N // p.2 ∈ p.1}

variable {N r : ℕ} {blk : Fin N → Fin r}

def chartParamRegular : Set (ChartParameters blk) :=
  {θ | (∀ i, chartDiagonal θ i ≠ 0) ∧ ∀ B, (chartPrincipal θ B).det ≠ 0}

def chartWrite (θ : ChartParameters blk) : ChartProfileCoordinate N → ℝ :=
  fun c => chartMarginal θ c.val.1 c.val.2

def chartSample (rep : Fin r → Fin N) {m : Fin r} (T : ChartBlockSubset blk m)
    (B : ChartActiveSet m) : Finset (Fin N) :=
  T.val ∪ (B.val.erase m).image rep

def chartRead (rep : Fin r → Fin N) (x : ChartProfileCoordinate N → ℝ) : ChartParameters blk
  | .inl i => 1 / x ⟨({i},i), by simp⟩
  | .inr (.inl ⟨(m,n),_⟩) =>
    let i := rep m
    let j := rep n
    (x ⟨({i},i), by simp⟩ - x ⟨({i,j},i), by simp⟩) * x ⟨({j},j), by simp⟩ /
      (x ⟨({i},i), by simp⟩ * x ⟨({i,j},j), by simp⟩)
  | .inr (.inr ⟨m,T,B,i⟩) =>
    x ⟨(chartSample rep T B,i.val), mem_union.mpr (Or.inl (mem_of_mem_erase i.property))⟩ /
      x ⟨({i.val},i.val), by simp⟩

private theorem chart_contDiff_det {I : Type*} [Fintype I] [DecidableEq I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : E → Matrix I I ℝ}
    (hM : ∀ i j, ContDiff ℝ ⊤ (fun x => M x i j)) :
    ContDiff ℝ ⊤ (fun x => (M x).det) := by
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hM (σ i) i)

private theorem chart_contDiff_diagonal (i : Fin N) :
    ContDiff ℝ ⊤ (fun θ : ChartParameters blk => chartDiagonal θ i) :=
  contDiff_apply ℝ (fun _ : ChartParameterIndex blk => ℝ) (.inl i)

private theorem chart_contDiff_coupling (m n : Fin r) :
    ContDiff ℝ ⊤ (fun θ : ChartParameters blk => chartCoupling θ m n) := by
  by_cases h : m = n
  · simp only [chartCoupling, dite_eq_left h]
    exact contDiff_const
  · simp only [chartCoupling, dite_eq_right h]
    exact contDiff_apply ℝ (fun _ : ChartParameterIndex blk => ℝ) (.inr (.inl ⟨(m,n),h⟩))

theorem chart_contDiff_principal_det (B : Finset (Fin r)) :
    ContDiff ℝ ⊤ (fun θ : ChartParameters blk => (chartPrincipal θ B).det) :=
  chart_contDiff_det fun i j => chart_contDiff_coupling i.val j.val

theorem chartParamRegular_open : IsOpen (chartParamRegular (blk := blk)) := by
  have heq : chartParamRegular (blk := blk) =
      (⋂ i : Fin N, {θ : ChartParameters blk | chartDiagonal θ i ≠ 0}) ∩
        ⋂ B : Finset (Fin r), {θ : ChartParameters blk | (chartPrincipal θ B).det ≠ 0} := by
    ext θ
    simp [chartParamRegular]
  rw [heq]
  exact (isOpen_iInter_of_finite fun i =>
      isOpen_ne_fun (chart_contDiff_diagonal i).continuous continuous_const).inter
    (isOpen_iInter_of_finite fun B =>
      isOpen_ne_fun (chart_contDiff_principal_det B).continuous continuous_const)

private theorem chart_contDiffAt_total (B : Finset (Fin r)) (m : B)
    {θ : ChartParameters blk} (hθ : θ ∈ chartParamRegular) :
    ContDiffAt ℝ ⊤ (fun θ : ChartParameters blk => chartBlockTotal θ B m) θ := by
  have hn : ContDiff ℝ ⊤ (fun θ : ChartParameters blk =>
      ((chartPrincipal θ B).updateCol m (fun _ => 1)).det) := by
    apply chart_contDiff_det
    intro i j
    simp only [Matrix.updateCol_apply]
    by_cases h : j = m
    · simpa only [ite_eq_left h] using (contDiff_const : ContDiff ℝ ⊤ (fun _ : ChartParameters blk => (1 : ℝ)))
    · simpa only [ite_eq_right h, chartPrincipal] using (chart_contDiff_coupling (blk := blk) i.val j.val)
  simp only [chartBlockTotal, Matrix.cramer_apply]
  exact hn.contDiffAt.div (chart_contDiff_principal_det B).contDiffAt (hθ.2 B)

private theorem chart_contDiff_freeWeight {m : Fin r} (T : ChartBlockSubset blk m)
    (B : ChartActiveSet m) (i : ChartFreeUser T) :
    ContDiff ℝ ⊤ (fun θ : ChartParameters blk => chartFreeWeight θ T B i) :=
  contDiff_apply ℝ (fun _ : ChartParameterIndex blk => ℝ) (.inr (.inr ⟨m,T,B,i⟩))

private theorem chart_contDiffAt_weight {m : Fin r} (T : ChartBlockSubset blk m)
    (B : ChartActiveSet m) (i : Fin N) {θ : ChartParameters blk} (hθ : θ ∈ chartParamRegular) :
    ContDiffAt ℝ ⊤ (fun θ : ChartParameters blk => chartWeight θ T B i) θ := by
  by_cases hi : i ∈ T.val.erase (T.val.min' T.property.1)
  · simpa only [chartWeight, dite_eq_left hi] using (chart_contDiff_freeWeight T B ⟨i,hi⟩).contDiffAt
  · simp only [chartWeight, dite_eq_right hi]
    exact (chart_contDiffAt_total B.val ⟨m,B.property⟩ hθ).sub
      (ContDiffAt.sum fun j _ => (chart_contDiff_freeWeight T B j).contDiffAt)

theorem chartWrite_contDiffAt {θ : ChartParameters blk} (hθ : θ ∈ chartParamRegular) :
    ContDiffAt ℝ ⊤ (chartWrite (blk := blk)) θ := by
  apply contDiffAt_pi.mpr
  intro c
  rcases c with ⟨⟨S,i⟩,hi⟩
  simp only [chartWrite, chartMarginal, dite_eq_left hi]
  exact (chart_contDiffAt_weight (chartBlockSlice (blk := blk) S i hi) (chartBlocks (blk := blk) S i hi) i hθ).div
    (chart_contDiff_diagonal i).contDiffAt (hθ.1 i)

theorem chartRead_contDiffAt (rep : Fin r → Fin N) {x : ChartProfileCoordinate N → ℝ}
    (hx : ∀ c, x c ≠ 0) : ContDiffAt ℝ ⊤ (chartRead (blk := blk) rep) x := by
  apply contDiffAt_pi.mpr
  have h (c : ChartProfileCoordinate N) : ContDiffAt ℝ ⊤ (fun y : ChartProfileCoordinate N → ℝ => y c) x :=
    (contDiff_apply ℝ (fun _ : ChartProfileCoordinate N => ℝ) c).contDiffAt
  intro c
  rcases c with i | ⟨⟨m,n⟩,hmn⟩ | ⟨m,T,B,i⟩
  · exact contDiffAt_const.div (h _) (hx _)
  · exact (((h _).sub (h _)).mul (h _)).div ((h _).mul (h _)) (mul_ne_zero (hx _) (hx _))
  · exact (h _).div (h _) (hx _)

open Lean Elab Command in
run_cmd do
  for n in [``chartParamRegular_open, ``chartWrite_contDiffAt, ``chartRead_contDiffAt] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
