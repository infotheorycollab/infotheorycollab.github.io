import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Realizes
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Replacement
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Signs
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RowAffinity
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
open MeasureTheory ProbabilityTheory Real InfoTheory Shift
open scoped RealInnerProductSpace
variable {ι : Type} [Fintype ι] {n : ℕ} {ρ : ℝ}
noncomputable section

def columns (x : ι → Word n) (j : Fin n) : Signs ι :=
  ⟨fun i => Quadratic.sign (x i j),fun i => by cases h : x i j <;> simp [Quadratic.sign,h]⟩

theorem product_index {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Signs ι → Test ι) (L : Signs ι → ι → X → ℝ)
    (ha : ∀ s, ∃ f : (A s).Space → X, MeasurePreserving f (A s).base μ ∧
      ∀ i z, (A s).L i z = L s i (f z)) (v : Fin n → Signs ι) :
    ∃ f : (sequence A (List.ofFn v)).Space → (Fin n → X),
      MeasurePreserving f (sequence A (List.ofFn v)).base (Measure.pi fun _ => μ) ∧
      ∀ i z, (sequence A (List.ofFn v)).L i z = ∏ j, L (v j) i (f z j) := by
  induction n with
  | zero =>
    rw [List.ofFn_zero,sequence]
    refine ⟨fun _ => Fin.elim0,⟨measurable_const,?_⟩,fun i z => ?_⟩
    · ext s hs
      rcases Set.eq_empty_or_nonempty s with h|⟨t,ht⟩
      · simp [h]
      have h : s = Set.univ := Set.eq_univ_of_forall fun x => (Subsingleton.elim t x) ▸ ht
      rw [h,Measure.map_apply measurable_const MeasurableSet.univ,Set.preimage_univ,
        measure_univ,measure_univ]
    simp [empty]
  | succ n ih =>
    rw [List.ofFn_succ,sequence]
    obtain ⟨f,hf,hL⟩ := ha (v 0)
    obtain ⟨g,hg,hR⟩ := ih (fun i => v i.succ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
    refine ⟨e.symm ∘ Prod.map f g,hp.comp (hf.prod hg),?_⟩
    intro i z
    change (A (v 0)).L i z.1 * (sequence A (List.ofFn (fun j : Fin n => v j.succ))).L i z.2 = _
    rw [hL,hR,Fin.prod_univ_succ]
    simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_zero,Fin.zero_succAbove,
      cast_eq]
    change _ = L (v 0) i (@Fin.cons n (fun _ => X) (f z.1) (g z.2) 0) *
      ∏ j : Fin n, L (v j.succ) i (@Fin.cons n (fun _ => X) (f z.1) (g z.2) j.succ)
    simp only [Fin.cons_zero,Fin.cons_succ]

theorem scalar_noise : stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian,charFun_gaussianReal]
  simp [Real.norm_eq_abs,← Complex.ofReal_pow,sq_abs,neg_div]

def gaussianWord (ρ : ℝ) (x : Word n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => ρ*Quadratic.sign (x i)

theorem vector_realizes (ρ : ℝ) (x : ι → Word n) :
    Realizes (sequence (noisy ρ) (List.ofFn (columns x))) (gaussianWord ρ ∘ x) := by
  obtain ⟨f,hf,hg⟩ := product_index (gaussianReal 0 1) (noisy ρ)
    (fun s i => likelihood (ρ*s.val i)) (fun s =>
      ⟨id,⟨measurable_id,(Measure.map_id (μ := stdGaussian ℝ)).trans scalar_noise⟩,
        fun _ _ => rfl⟩) (columns x)
  refine ⟨WithLp.toLp 2 ∘ f,(PiLp.continuous_toLp 2 _).measurable.comp hf.measurable,?_,?_⟩
  · rw [← Measure.map_map (by fun_prop) hf.measurable,hf.map_eq,map_pi_eq_stdGaussian]
  intro i z
  rw [hg]
  simp only [likelihood,← exp_sum,Function.comp_apply,gaussianWord,PiLp.inner_apply,
    EuclideanSpace.real_norm_sq_eq,WithLp.ofLp_toLp,columns,Real.norm_eq_abs,sq_abs,
    Finset.sum_sub_distrib,Finset.sum_div,Real.inner_apply]
  all_goals congr 1 <;> simp [mul_comm]

end

run_cmd do
  for result in #[``product_index, ``scalar_noise, ``vector_realizes] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
