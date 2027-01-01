import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.JointTail
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.PhaseReadout
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The actual normalized box spline and the cutoff mass under its product law. -/
noncomputable section
open Matrix Real Finset MeasureTheory
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator ENNReal
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Window
variable {d L q M : ℕ} {I : Type} [Fintype I] [DecidableEq I] {δ : ℝ}

lemma mirrored (x : Words L q) :
    score (fun i => (x i).rev) = size L q-1-score x := by
  have he : score (fun i => (x i).rev) + score x = q*(L-1) := by
    unfold score
    rw [← Finset.sum_add_distrib]
    have h (i : Fin q) : (x i).rev.val + (x i).val = L-1 := by
      rw [Fin.val_rev];omega
    simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  unfold size; omega

lemma boxes_rev (i : Fin (size L q)) : boxes L q i.rev = boxes L q i := by
  let e : Words L q ≃ Words L q := Equiv.piCongrRight fun _ => Fin.revPerm
  have h (x : Words L q) : score x = i.val ↔ score (e x) = i.rev.val := by
    change score x=i.val ↔ score (fun j => (x j).rev)=_
    rw [mirrored,Fin.val_rev]
    have h := mem_range.mp (score_bound x)
    omega
  have he : (univ.filter fun x : Words L q => score x=i.val).card =
      (univ.filter fun x : Words L q => score x=i.rev.val).card :=
    Finset.card_equiv e (by intro x; simp only [mem_filter,mem_univ,true_and,h])
  unfold boxes
  rw [he]

def abscissa (i : Fin M) : ℝ := (2*(i.val:ℝ)+1-M)/M

lemma abs_abscissa (i : Fin M) : |abscissa i| ≤ 1 := by
  have hi : (i.val:ℝ)+1 ≤ M := by exact_mod_cast i.isLt
  have hm : (0:ℝ)<M := by linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  rw [abscissa,abs_div,abs_of_pos hm,div_le_iff₀ hm,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val]

lemma abscissa_rev (i : Fin M) : abscissa i.rev = -abscissa i := by
  have h : i.rev.val+i.val+1=M := by rw [Fin.val_rev];omega
  have hh : (i.rev.val:ℝ)+i.val+1=M := by exact_mod_cast h
  rw [abscissa,abscissa,← neg_div]
  congr 1;linarith

def amplitude (L q : ℕ) (i : Fin (size L q)) := boxes L q i/√(energy (size L q) (boxes L q))

lemma amp_norm (hl : 1 ≤ L) (hq : 1 ≤ q) :
    ∑ i, amplitude L q i ^2 = 1 := by
  have h := energy_pos hl hq
  simp only [amplitude,div_pow,sq_sqrt h.le,← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun i => boxes L q i^2)]
  exact div_self h.ne'

def spline (hl : 1 ≤ L) (hq : 1 ≤ q) : PMF (Fin (size L q)) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (amplitude L q i ^2))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),amp_norm hl hq];simp)

lemma mass_one (hl : 1 ≤ L) (hq : 1 ≤ q) (i : Fin (size L q)) :
    (spline hl hq).toMeasure.real {i}=amplitude L q i^2 := by
  rw [Measure.real,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    spline,PMF.ofFintype_apply,ENNReal.toReal_ofReal (sq_nonneg _)]

lemma abc_centered (hl : 1 ≤ L) (hq : 1 ≤ q) :
    ∫ i, abscissa i ∂(spline hl hq).toMeasure = 0 := by
  rw [integral_fintype (Integrable.of_finite)]
  simp only [mass_one,smul_eq_mul]
  have h := Equiv.sum_comp (Fin.revPerm (n:=size L q)) fun i => amplitude L q i ^2 * abscissa i
  simp only [Fin.revPerm_apply,abscissa_rev,amplitude,boxes_rev,mul_neg,sum_neg_distrib] at h
  unfold amplitude
  linarith

def productKet (L q : ℕ) (x : I → Fin (size L q)) : ℂ := ∏ i, (amplitude L q (x i):ℂ)

lemma product_weight (x : I → Fin (size L q)) :
    ‖productKet L q x‖^2 = ∏ i, amplitude L q (x i)^2 := by
  simp [productKet,norm_prod,← Finset.prod_pow]

lemma product_norm (hl : 1 ≤ L) (hq : 1 ≤ q) :
    ∑ x : I → Fin (size L q), ‖productKet L q x‖^2 = 1 := by
  have ht := Fintype.prod_sum (fun (_ : I) (i : Fin (size L q)) => amplitude L q i^2)
  simp only [amp_norm hl hq,prod_const_one] at ht
  simpa only [product_weight] using ht.symm

lemma product_event (hl : 1 ≤ L) (hq : 1 ≤ q)
    (s : Set (I → Fin (size L q))) [DecidablePred (· ∈ s)] :
    (Measure.pi (fun _ : I => (spline hl hq).toMeasure)).real s =
      ∑ x, if x ∈ s then ‖productKet L q x‖^2 else 0 := by
  rw [← integral_indicator_one (Set.toFinite s).measurableSet,integral_fintype Integrable.of_finite]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ s
  · simp only [Set.indicator_of_mem h,Pi.one_apply,smul_eq_mul,mul_one,if_pos h,product_weight,
      Measure.real,Measure.pi_singleton,ENNReal.toReal_prod]
    exact prod_congr rfl (fun i _ => mass_one hl hq _)
  simp [h]

theorem input_tail (hl : 1 ≤ L) (hq : 1 ≤ q)
    (ht : Tropp I d (spline hl hq).toMeasure) (A : Frame d I)
    (hd : 0 < d) (hp : 0 < δ) (hh : δ ≤ 1) :
    (∑ x : I → Fin (size L q), if radius d δ ≤ ‖∑ i, abscissa (x i) • A.B i‖
      then ‖productKet L q x‖^2 else 0) ≤ δ := by
  have h := bernstein ht A.B A.herm A.norm A.variance abscissa Integrable.of_finite
    (abc_centered hl hq) abs_abscissa hd hp hh
  classical
  rw [product_event] at h
  exact h
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
