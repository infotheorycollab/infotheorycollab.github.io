import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.StopVariance
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real Filter Topology
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] {n m k R : ℕ} {ρ q : ℝ}
noncomputable section

variable {Ω : ℕ → Type} [∀ j, Fintype (Ω j)]

/-- Events holding with probability tending to one. A nonnegative majorant
of the failure indicator is required only for sufficiently large indices. -/
def likely (P : ∀ j, ProbDist (Ω j)) : Filter (Σ j, Ω j) where
  sets := {s | ∃ e : ∀ j, Ω j → ℝ,
    Tendsto (fun j => ∑ i, (P j).pmf i * e j i) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ i, 0 ≤ e j i ∧ (e j i < 1 → (⟨j,i⟩ : Σ j, Ω j) ∈ s)}
  univ_sets := ⟨fun _ _ => 0,by simp,Eventually.of_forall fun _ _ => ⟨le_rfl,fun _ => trivial⟩⟩
  sets_of_superset := by
    rintro s t ⟨e,he,ht⟩ h
    refine ⟨e,he,?_⟩
    filter_upwards [ht] with j hj i
    exact ⟨(hj i).1,fun hi => h ((hj i).2 hi)⟩
  inter_sets := by
    rintro s t ⟨e,he,ht⟩ ⟨f,hf,hu⟩
    refine ⟨fun j i => e j i+f j i,?_,?_⟩
    · simp only [mul_add,Finset.sum_add_distrib]
      simpa only [add_zero] using he.add hf
    filter_upwards [ht,hu] with j hj hk i
    exact ⟨add_nonneg (hj i).1 (hk i).1,fun hi =>
      ⟨(hj i).2 (lt_of_le_of_lt (le_add_of_nonneg_right (hk i).1) hi),
       (hk i).2 (lt_of_le_of_lt (le_add_of_nonneg_left (hj i).1) hi)⟩⟩

theorem likely_index (P : ∀ j, ProbDist (Ω j)) :
    Tendsto Sigma.fst (likely P) atTop := by
  intro s hs
  refine ⟨fun _ _ => 0,by simp,?_⟩
  filter_upwards [hs] with j hj i
  exact ⟨le_rfl,fun _ => hj⟩

theorem likely_sq (P : ∀ j, ProbDist (Ω j)) (f : (Σ j, Ω j) → ℝ)
    (h : Tendsto (fun j => ∑ i, (P j).pmf i * (f ⟨j,i⟩)^2) atTop (𝓝 0)) :
    Tendsto f (likely P) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  refine ⟨fun j i => f ⟨j,i⟩ ^ 2 / ε^2,?_,?_⟩
  · simp only [← mul_div_assoc,← Finset.sum_div]
    simpa only [zero_div] using h.div_const (ε^2)
  refine Eventually.of_forall fun j i => ⟨by positivity,fun hi => ?_⟩
  change dist (f ⟨j,i⟩) 0 < ε
  rw [Real.dist_eq,sub_zero]
  have h' := (div_lt_one (sq_pos_of_pos he)).mp hi
  nlinarith [sq_abs (f ⟨j,i⟩)]

theorem likely_mean (P : ∀ j, ProbDist (Ω j)) (f : (Σ j, Ω j) → ℝ) {a C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (h : Tendsto f (likely P) (𝓝 a)) :
    Tendsto (fun j => ∑ i, (P j).pmf i * f ⟨j,i⟩) atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hv' : {x | dist (f x) a < ε/2} ∈ likely P := Metric.tendsto_nhds.mp h _ (half_pos he)
  obtain ⟨e,he',he''⟩ := hv'
  have hi := he'.const_mul (C+|a|)
  rw [mul_zero] at hi
  filter_upwards [he'',hi.eventually (gt_mem_nhds (half_pos he))] with j hj hk
  have hu (i) : |f ⟨j,i⟩-a| ≤ ε/2+(C+|a|)*e j i := by
    have hp := (abs_nonneg _).trans (hf ⟨j,i⟩)
    by_cases ht : e j i < 1
    · have hh : dist (f ⟨j,i⟩) a < ε/2 := (hj i).2 ht
      rw [Real.dist_eq] at hh
      exact hh.le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hj i).1))
    exact (abs_sub _ _).trans ((add_le_add (hf _) le_rfl).trans
      (le_add_of_nonneg_of_le (half_pos he).le (le_mul_of_one_le_right (by positivity) (le_of_not_gt ht))))
  have hv := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hu i) ((P j).nonneg i)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul,
    mul_left_comm ((P j).pmf _) (C+|a|),← Finset.mul_sum] at hv
  rw [Real.dist_eq,show (∑ i, (P j).pmf i * f ⟨j,i⟩)-a = ∑ i, (P j).pmf i * (f ⟨j,i⟩-a)
    by simp [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ProbDist.sum_one]]
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  simp only [abs_mul,abs_of_nonneg ((P j).nonneg _)]
  exact hv.trans_lt (by linarith)

end

run_cmd do
  for result in #[``likely_index, ``likely_sq, ``likely_mean] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
