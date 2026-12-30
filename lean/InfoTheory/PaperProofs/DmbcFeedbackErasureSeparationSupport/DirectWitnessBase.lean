import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardCommon
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Bounds

/-! General additive channels and entropy formulas for two receivers. -/
namespace InfoTheory.PaperProofs.Dmbc
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
noncomputable section

theorem uniformizes_add {G : Type} [Fintype G] [AddGroup G] (p : ProbDist G) :
    uniformizes (fun x : G => Equiv.addLeft x) p := by
  refine ⟨.uniform,fun b _ c => ?_⟩
  simp [ProbDist.uniform]
  simp only [← eq_sub_iff_add_eq]
  simp

theorem uniformizable_add {ι G : Type} [Fintype ι] [Fintype G] [AddGroup G]
    {H : ι → Type} [∀ i, Fintype (H i)] [∀ i, AddGroup (H i)]
    (μ : ProbDist (Bundle G H)) :
    Uniformizable (fun x : G => Equiv.addLeft x) (fun i (x : H i) => Equiv.addLeft x) μ :=
  ⟨uniformizes_add _, fun i => uniformizes_add _⟩

namespace Examples
abbrev idxFn {ι : Type} [Fintype ι] (α : ι → Type) [∀ i, Fintype (α i)] : Fintype (∀ i, α i) := inferInstance
abbrev boolFn (α : Type) [Fintype α] : Fintype (Bool → α) := idxFn (fun _ : Bool => α)
attribute [local instance 2000] boolFn
variable {A X Z B : Type} [Fintype A] [Fintype X] [Fintype Z] [Fintype B]

def bits (x : A × A) : Bool → A := fun i => if i then x.2 else x.1

lemma bits_inj : Function.Injective (bits (A := A)) := by
  intro a b h
  exact Prod.ext (congrFun h false) (congrFun h true)

lemma recover : Pair.Recover (@proj Bool (fun _ => A)) := by
  intro a b h
  funext i
  cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

lemma hc_extend (p : ProbDist Z) (q : Z → ProbDist X) (g : Z → X → A) :
    Hc (extend p q) (fun a => g a.1 a.2) Prod.fst =
      ∑ z, p.pmf z * shannonEntropy ((q z).map (g z)) := by
  have h := map_extend p q id g (fun z => (q z).map (g z)) (fun _ => rfl)
  rw [map_id'] at h
  have e := condEntropy_extend p (fun z => (q z).map (g z))
  rw [← h, map_comp_eq] at e
  exact e

lemma hc_full (p : ProbDist Z) (q : Z → ProbDist X) :
    Hc (extend p q) Prod.snd Prod.fst = ∑ z, p.pmf z * shannonEntropy (q z) :=
  condEntropy_extend _ _

abbrev Law (A : Type) [Fintype A] := ProbDist (Bundle Bool (fun _ : Bool => A))

lemma hb (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    shannonEntropy (.bernoulli p h₀ h₁) = binaryEntropy p := by
  simp [shannonEntropy, ProbDist.bernoulli, Fintype.sum_bool, binaryEntropy, add_comm]

lemma log_two : log2 2 = 1 := by
  exact div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

lemma common_bit (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (q : Bool → ProbDist (Bool → A)) :
    common (extend (.bernoulli p h₀ h₁) q) = 1 - binaryEntropy p := by
  unfold common
  rw [extend_fst (.bernoulli p h₀ h₁) q, hb]
  simp [log_two]

lemma marg_uniform [Nonempty A] (p : ProbDist Bool) (q : Bool → ProbDist (Bool → A))
    (h : ∀ i z, (q z).map (fun x => x i) = ProbDist.uniform) (i : Bool) :
    Pair.entropy (extend p q) proj i = log2 (Fintype.card A) := by
  have eq := hc_extend p q (fun _ x => x i)
  simp_rw [h i, Known.shannonEntropy_uniform, ← sum_mul, p.sum_one, one_mul] at eq
  exact eq

lemma baseline_zero (μ : Law A)
    (h : ∀ i, Pair.entropy μ proj i = log2 (Fintype.card A)) :
    baseline μ = 0 := by
  funext i
  rw [baseline_eq μ i, Pair.base_pair]
  exact sub_eq_zero.mpr (h i).symm

end Examples
end
end InfoTheory.PaperProofs.Dmbc
