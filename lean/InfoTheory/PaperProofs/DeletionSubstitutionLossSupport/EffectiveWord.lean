import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.VectorLift
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LossSplit
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
open MeasureTheory ProbabilityTheory Real InfoTheory Shift
open scoped RealInnerProductSpace
variable {ι : Type} [Fintype ι] {n : ℕ} {ρ : ℝ}
noncomputable section
open Translation
open scoped ENNReal

def effective (hr : ρ ∈ Interior) (p : ProbDist ι) (x : ι → Word n) : ProbDist (Word n) where
  pmf y := ∑ i, p.pmf i * (row hr (x i)).pmf y
  nonneg y := Finset.sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (ProbDist.nonneg _ _)
  sum_one := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,ProbDist.sum_one,mul_one]

theorem effective_pos (hr : ρ ∈ Interior) (p : ProbDist ι) (x : ι → Word n) (y : Word n) :
    0 < (effective hr p x).pmf y := by
  have hi : ∃ i, 0 < p.pmf i := by
    by_contra! h
    have := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    rw [p.sum_one] at this
    norm_num at this
  obtain ⟨i,hi⟩ := hi
  exact lt_of_lt_of_le (mul_pos hi (row_pos hr (x i) y))
    (Finset.single_le_sum (s := Finset.univ) (fun j _ =>
      mul_nonneg (p.nonneg j) (ProbDist.nonneg (row hr (x j)) y)) (Finset.mem_univ i))

def bitInfo (hr : ρ ∈ Interior) (p : ProbDist ι) (x : ι → Word n) :=
  ∑ i, p.pmf i * Translation.cost (row hr (x i)) (effective hr p x)

theorem row_weight (hr : ρ ∈ Interior) (x y : Word n) :
    (row hr x).pmf y = Quadratic.weight (Quadratic.flips x ⟨hr.1.le,hr.2.le⟩) y := by
  unfold row
  simp only [InfoTheory.Bridge.dmcRow,DMC.power,Quadratic.weight,Quadratic.flips]
  apply Finset.prod_congr rfl
  intro j _
  cases hx : x j <;> cases hy : y j <;> simp [symm,bsc,Quadratic.sign] <;> ring

theorem vector_binary (hr : ρ ∈ Interior) (hl : ρ ≤ 1/2)
    (p : ProbDist ι) (x : ι → Word n) :
    info (sequence (bits hr.1.le hl) (List.ofFn (columns x))) p = bitInfo hr p x := by
  let A := sequence (bits hr.1.le hl) (List.ofFn (columns x))
  let μ := Measure.pi (fun _ : Fin n => fair)
  obtain ⟨f,hf,hg⟩ := product_index fair (bits hr.1.le hl)
    (fun s i => response (ρ*s.val i)) (fun s =>
      ⟨id,⟨measurable_id,Measure.map_id⟩,fun _ _ => rfl⟩) (columns x)
  let d := (2:ℝ)^n
  have hd : 0 < d := by unfold d; positivity
  have he (i : ι) (z : A.Space) : A.L i z = d*(row hr (x i)).pmf (f z) := by
    rw [show A.L i z = _ from hg i z,row_weight]
    simp only [Quadratic.weight,Quadratic.flips,Finset.prod_div_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,columns]
    rw [mul_div_cancel₀ _ hd.ne']
    apply Finset.prod_congr rfl
    intro j _
    cases (f z j) <;> simp [Quadratic.sign,response,sub_eq_add_neg]
  have hm (z : A.Space) : mass A p z = d*(effective hr p x).pmf (f z) := by
    simp only [mass,he,effective,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  let g := fun y => ∑ i, p.pmf i * (row hr (x i)).pmf y *
    log ((row hr (x i)).pmf y/(effective hr p x).pmf y)
  have ht : density A p = fun z => d*g (f z) := by
    funext z
    rw [density_ratio,hm]
    unfold g
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [he,log_mul hd.ne' (row_pos hr _ _).ne',log_mul hd.ne' (effective_pos hr _ _ _).ne',
      log_div (row_pos hr _ _).ne' (effective_pos hr _ _ _).ne']
    ring
  have hf' (y : Word n) : μ.real {y} = d⁻¹ := by
    have h (b : Bool) : fair {b} = (2:ℝ≥0∞)⁻¹ := by cases b <;> simp [fair]
    simp [μ,Measure.real,Measure.pi_singleton,h,d]
  change (∫ z, density A p z ∂A.base) = _
  rw [ht,← integral_map hf.measurable.aemeasurable
    ((measurable_of_finite (fun y => d*g y)).aestronglyMeasurable),hf.map_eq,
    integral_fintype Integrable.of_finite]
  simp only [show Measure.pi (fun _ : Fin n => fair) = μ from rfl,hf',smul_eq_mul,
    inv_mul_cancel_left₀ hd.ne']
  unfold g bitInfo Translation.cost
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,mul_assoc]

theorem effective_replacement (hr : ρ ∈ Interior) (hl : ρ ≤ 1/2)
    (p : ProbDist ι) (x : ι → Word n) :
    |bitInfo hr p x - information p (gaussianWord ρ ∘ x)| ≤ n*(22*ρ^4) := by
  have h := word_replacement hr.1.le hl (List.ofFn (columns x)) p
  rw [vector_binary hr hl,(vector_realizes ρ x).eq_info p,List.length_ofFn] at h
  exact h

end

run_cmd do
  for result in #[``effective_pos, ``row_weight, ``vector_binary, ``effective_replacement] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Observation
