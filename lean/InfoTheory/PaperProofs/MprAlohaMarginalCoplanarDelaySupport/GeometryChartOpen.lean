import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryChartBase
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryChartInverse
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryChartDimension

/-! The strict feasible piece is open in parameter space, and its
image lies in the required block stratum. -/

open Filter Finset MeasureTheory Set
open scoped Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

variable {N r : ℕ} {blk : Fin N → Fin r}

abbrev ChartDifferentContexts {N r : ℕ} (blk : Fin N → Fin r) :=
  {p : Finset (Fin N) × Finset (Fin N) × Fin N //
    p.1 ⊆ p.2.1 ∧ p.2.2 ∈ p.1 ∧
      (p.1.filter (fun j => blk j = blk p.2.2) ≠ p.2.1.filter (fun j => blk j = blk p.2.2) ∨
        p.1.image blk ≠ p.2.1.image blk)}

abbrev ChartInactiveBlock {N r : ℕ} (blk : Fin N → Fin r) :=
  {p : Finset (Fin N) × Fin r // p.2 ∉ p.1.image blk}

def chartStrictDomain : Set (ChartParameters blk) :=
  {θ | θ ∈ chartParamRegular ∧
    (∀ i, 1 < chartDiagonal θ i) ∧
    (∀ p : {p : Fin r × Fin r // p.1 ≠ p.2},
      0 < chartCoupling θ p.val.1 p.val.2 ∧ chartCoupling θ p.val.1 p.val.2 < 1) ∧
    (∀ c : ChartProfileCoordinate N, 0 < chartWrite θ c ∧ chartWrite θ c < 1) ∧
    (∀ c : ChartDifferentContexts blk,
      chartMarginal θ c.val.2.1 c.val.2.2 < chartMarginal θ c.val.1 c.val.2.2) ∧
    ∀ c : ChartInactiveBlock blk, chartPlane θ c.val.1 c.val.2 < 1}

theorem chartBase_mem_strictDomain {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    chartBase (blk := blk) ε ∈ chartStrictDomain := by
  refine ⟨chartBase_regular hε0.le hε1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    norm_num [chartDiagonal, chartBase]
  · intro p
    simpa only [chartCoupling, dif_neg p.property, chartBase] using And.intro hε0 hε1
  · intro c
    exact chartBase_positive_and_lt_one hε0.le hε1 c.property
  · intro c
    exact (chartBase_mono_and_strict hε0 hε1 c.property.1 c.property.2.1).2 c.property.2.2
  · intro c
    exact chartBase_inactive_lt hε0.le hε1 c.val.1 c.property

theorem chartStrictDomain_feasible {θ : ChartParameters blk} (hθ : θ ∈ chartStrictDomain) :
    ChartFeasible θ := by
  obtain ⟨hreg, _, hC, hq, hmono, hplane⟩ := hθ
  refine ⟨hreg, ?_, ?_, fun S i hi => (hq ⟨(S,i),hi⟩).1,
    fun S i hi => (hq ⟨(S,i),hi⟩).2.le, ?_, fun S m hm => (hplane ⟨(S,m),hm⟩).le⟩
  · intro m n
    by_cases h : m = n
    · simp [chartCoupling,h]
    · exact (hC ⟨(m,n),h⟩).1.le
  · exact fun {m n} h => (hC ⟨(m,n),h⟩).2
  · intro S S' hSS' i hi
    by_cases hc : S.filter (fun j => blk j = blk i) ≠ S'.filter (fun j => blk j = blk i) ∨
      S.image blk ≠ S'.image blk
    · exact (hmono ⟨(S,S',i),hSS',hi,hc⟩).le
    · push_neg at hc
      simp only [chartMarginal, dif_pos hi, dif_pos (hSS' hi)]
      rw [show chartBlockSlice (blk := blk) S i hi = chartBlockSlice S' i (hSS' hi) from Subtype.ext hc.1,
        show chartBlocks (blk := blk) S i hi = chartBlocks S' i (hSS' hi) from Subtype.ext hc.2]

private theorem chart_coupling_continuous (m n : Fin r) :
    Continuous (fun θ : ChartParameters blk => chartCoupling θ m n) := by
  by_cases h : m = n
  · simp only [chartCoupling, dif_pos h]; exact continuous_const
  · simp only [chartCoupling, dif_neg h]; exact continuous_apply _

private theorem chart_marginal_continuousAt (S : Finset (Fin N)) (i : Fin N)
    {θ : ChartParameters blk} (hθ : θ ∈ chartParamRegular) :
    ContinuousAt (fun x : ChartParameters blk => chartMarginal x S i) θ := by
  by_cases hi : i ∈ S
  · exact (continuous_apply (⟨(S,i),hi⟩ : ChartProfileCoordinate N)).continuousAt.comp
      (chartWrite_contDiffAt hθ).continuousAt
  · simp only [chartMarginal, dif_neg hi]
    exact continuousAt_const

private theorem chart_plane_contDiffAt (S : Finset (Fin N)) (m : Fin r)
    {θ : ChartParameters blk} (hθ : θ ∈ chartParamRegular) :
    ContDiffAt ℝ ⊤ (fun x : ChartParameters blk => chartPlane x S m) θ := by
  have hc (n : Fin r) : ContDiffAt ℝ ⊤ (fun x : ChartParameters blk => chartCoupling x m n) θ := by
    by_cases h : m = n
    · simp only [chartCoupling,dif_pos h]; exact contDiffAt_const
    · simp only [chartCoupling,dif_neg h]; exact contDiffAt_apply ℝ _ _ _
  unfold chartPlane
  refine ContDiffAt.sum fun i hi => (hc (blk i)).mul ?_
  have hq := contDiffAt_pi.mp (chartWrite_contDiffAt hθ) (⟨(S,i),hi⟩ : ChartProfileCoordinate N)
  exact ((contDiff_apply ℝ (fun _ : ChartParameterIndex blk => ℝ) (.inl i)).contDiffAt.mul hq)

theorem chartStrictDomain_open : IsOpen (chartStrictDomain (blk := blk)) := by
  apply isOpen_iff_eventually.mpr
  intro θ hθ
  obtain ⟨hreg, hdiag, hC, hq, hmono, hplane⟩ := hθ
  have evD : ∀ᶠ x : ChartParameters blk in 𝓝 θ, ∀ i, 1 < chartDiagonal x i := by
    apply eventually_all.mpr
    intro i
    have hc : ContinuousAt (fun x : ChartParameters blk => chartDiagonal x i) θ :=
      (continuous_apply (Sum.inl i : ChartParameterIndex blk)).continuousAt
    exact continuousAt_const.eventually_lt hc (hdiag i)
  have evC : ∀ᶠ x : ChartParameters blk in 𝓝 θ,
      ∀ p : {p : Fin r × Fin r // p.1 ≠ p.2},
        0 < chartCoupling x p.val.1 p.val.2 ∧ chartCoupling x p.val.1 p.val.2 < 1 :=
    eventually_all.mpr fun p =>
      let hc := (chart_coupling_continuous (blk := blk) p.val.1 p.val.2).continuousAt
      (continuousAt_const.eventually_lt hc (hC p).1).and
        (hc.eventually_lt continuousAt_const (hC p).2)
  have evQ : ∀ᶠ x : ChartParameters blk in 𝓝 θ,
      ∀ c : ChartProfileCoordinate N, 0 < chartWrite x c ∧ chartWrite x c < 1 :=
    eventually_all.mpr fun c =>
      let hc := chart_marginal_continuousAt c.val.1 c.val.2 hreg
      (continuousAt_const.eventually_lt hc (hq c).1).and
        (hc.eventually_lt continuousAt_const (hq c).2)
  have evM : ∀ᶠ x : ChartParameters blk in 𝓝 θ, ∀ c : ChartDifferentContexts blk,
      chartMarginal x c.val.2.1 c.val.2.2 < chartMarginal x c.val.1 c.val.2.2 :=
    eventually_all.mpr fun c => (chart_marginal_continuousAt c.val.2.1 c.val.2.2 hreg).eventually_lt
      (chart_marginal_continuousAt c.val.1 c.val.2.2 hreg) (hmono c)
  have evP : ∀ᶠ x : ChartParameters blk in 𝓝 θ, ∀ c : ChartInactiveBlock blk,
      chartPlane x c.val.1 c.val.2 < 1 :=
    eventually_all.mpr fun c => (chart_plane_contDiffAt c.val.1 c.val.2 hreg).continuousAt.eventually_lt
      continuousAt_const (hplane c)
  filter_upwards [chartParamRegular_open.mem_nhds hreg, evD, evC, evQ, evM, evP] with _ hx ha hc hq hm hp
  exact ⟨hx,ha,hc,hq,hm,hp⟩

theorem chartStrictDomain_smooth_piece (rep : Fin r → Fin N) (hrep : Function.RightInverse rep blk) :
    let U := chartStrictDomain (blk := blk)
    U.Nonempty ∧ IsOpen U ∧ chartWrite '' U ⊆ profileBlockStratum blk ∧
    (∀ θ ∈ U, ContDiffAt ℝ ⊤ chartWrite θ) ∧
    (∀ x ∈ chartWrite '' U, ContDiffAt ℝ ⊤ (chartRead (blk := blk) rep) x) ∧
    LeftInvOn (chartRead rep) chartWrite U ∧
    Topology.IsEmbedding (fun θ : U => chartWrite (blk := blk) θ.val) ∧
    (∀ θ ∈ U, Function.Injective (fderiv ℝ chartWrite θ)) := by
  let U := chartStrictDomain (blk := blk)
  have ho := chartStrictDomain_open (blk := blk)
  have hw (θ : ChartParameters blk) (hθ : θ ∈ U) : ContDiffAt ℝ ⊤ chartWrite θ :=
    chartWrite_contDiffAt hθ.1
  have hr (x : ChartProfileCoordinate N → ℝ) (hx : x ∈ chartWrite '' U) :
      ContDiffAt ℝ ⊤ (chartRead (blk := blk) rep) x := by
    obtain ⟨θ,hθ,rfl⟩ := hx
    exact chartRead_contDiffAt rep (fun c => ((hθ.2.2.2.1 c).1).ne')
  have hl : LeftInvOn (chartRead rep) chartWrite U :=
    fun θ hθ => chartRead_write rep hrep (chartStrictDomain_feasible hθ)
  have hcc : ContinuousOn chartWrite U := fun θ hθ => (hw θ hθ).continuousAt.continuousWithinAt
  have hcr : ContinuousOn (chartRead (blk := blk) rep) (chartWrite '' U) :=
    fun x hx => (hr x hx).continuousAt.continuousWithinAt
  refine ⟨⟨chartBase (1/2), chartBase_mem_strictDomain (by norm_num) (by norm_num)⟩,
    ho, ?_, hw, hr, hl, chart_embedding_of_leftInvOn hcc hcr hl, ?_⟩
  · rintro _ ⟨θ,hθ,rfl⟩
    exact chartWrite_mem_stratum (chartStrictDomain_feasible hθ)
  · intro θ hθ
    exact chart_derivative_injective ho hl hθ ((hw θ hθ).differentiableAt (by decide))
      ((hr _ (mem_image_of_mem _ hθ)).differentiableAt (by decide))

open Lean Elab Command in
run_cmd do
  for n in [``chartBase_mem_strictDomain, ``chartStrictDomain_feasible, ``chartStrictDomain_open,
      ``chartStrictDomain_smooth_piece] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
