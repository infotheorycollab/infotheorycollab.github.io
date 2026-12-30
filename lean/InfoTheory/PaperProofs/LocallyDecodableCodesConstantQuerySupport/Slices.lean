import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Moments
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Averages

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

def side (A : Finset (Word k)) (i : Fin k) (b : Bool) := A.filter fun x => x i = b

lemma sides (A : Finset (Word k)) (i : Fin k) :
    Disjoint (side A i false) (side A i true) ∧ side A i false ∪ side A i true = A := by
  constructor
  · exact disjoint_filter.mpr fun _ _ a b => by simp [a] at b
  · ext x
    simp only [mem_union,side,mem_filter]
    cases x i <;> simp

lemma sumSides (A : Finset (Word k)) (i : Fin k) (f : Word k → ℝ) :
    ∑ x ∈ A, bitSign (x i) * f x =
      (∑ x ∈ side A i false, f x) - ∑ x ∈ side A i true, f x := by
  have e := sum_union (f := fun x => bitSign (x i) * f x) (sides A i).1
  rw [(sides A i).2] at e
  rw [e,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2,bitSign_false,one_mul]
  · apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2,bitSign_true,neg_one_mul]

structure Balanced (A : Finset (Word k)) (i : Fin k) : Prop where
  pos : ∀ b, (side A i b).Nonempty
  third : ∀ b, (A.card : ℝ) ≤ 3 * (side A i b).card

lemma balanced {A : Finset (Word k)} (ha : A.Nonempty) {i : Fin k} {η : ℝ}
    (he : η ≤ 1/3) (hb : |corr A (fun _ => 1) i| ≤ η) : Balanced A i := by
  have hd : (0:ℝ) < A.card := Nat.cast_pos.mpr ha.card_pos
  have e := card_union_of_disjoint (sides A i).1
  rw [(sides A i).2] at e
  have es : (A.card : ℝ) = (side A i false).card + ((side A i true).card : ℝ) := by
    exact_mod_cast e
  unfold corr at hb
  rw [sumSides,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at hb
  have hlo := (le_div_iff₀ hd).mp (abs_le.mp hb).1
  have hhi := (div_le_iff₀ hd).mp (abs_le.mp hb).2
  have ht : ∀ b, (A.card : ℝ) ≤ 3 * (side A i b).card := by
    intro b
    cases b <;> linarith [mul_le_mul_of_nonneg_right he hd.le]
  refine ⟨fun b => card_pos.mp ?_,ht⟩
  exact Nat.cast_pos (α := ℝ) |>.mp (by linarith [ht b])

def conditional {A : Finset (Word k)} {i : Fin k} (H : Balanced A i) (C : Code k n)
    (b : Bool) := (Law.uniform (side A i b) (H.pos b)).map C

lemma sideAverage {A : Finset (Word k)} {i : Fin k} (H : Balanced A i) (C : Code k n)
    (b : Bool) (f : Word n → ℝ) :
    (∑ x ∈ side A i b, f (C x)) =
      ((side A i b).card : ℝ) * (conditional H C b).avg f := by
  have hd : (0:ℝ) < (side A i b).card := Nat.cast_pos.mpr (H.pos b).card_pos
  simp only [conditional,Law.uniform,Law.map]
  field_simp

lemma fair_bias {A : Finset (Word k)} {i : Fin k} (H : Balanced A i) (C : Code k n)
    (f : Word n → ℝ) :
    let p := (conditional H C false).avg f
    let m := (conditional H C true).avg f
    corr A (fun x => f (C x)) i = (p-m)/2 + corr A (fun _ => 1) i * ((p+m)/2) := by
  intro p m
  have e := card_union_of_disjoint (sides A i).1
  rw [(sides A i).2] at e
  have es : (A.card : ℝ) = (side A i false).card + ((side A i true).card : ℝ) := by
    exact_mod_cast e
  have hd : (0:ℝ) < A.card := by
    rw [es]
    exact add_pos (Nat.cast_pos.mpr (H.pos _).card_pos) (Nat.cast_pos.mpr (H.pos _).card_pos)
  unfold corr
  rw [sumSides,sumSides,sideAverage H C false f,sideAverage H C true f,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold p m
  field_simp
  rw [es]
  ring

open Lean in
run_cmd do
  for nm in #[``sides, ``sumSides, ``balanced, ``sideAverage, ``fair_bias] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
