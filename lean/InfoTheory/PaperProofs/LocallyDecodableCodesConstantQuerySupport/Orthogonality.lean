import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Choose

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {v : V} {P : Law (V → Bool)} {r t τ : ℝ}

abbrev Dual2 (V : Type) [AddCommGroup V] [Module (ZMod 2) V] := V →ₗ[ZMod 2] ZMod 2

def asBool (a : ZMod 2) := decide (a = 1)
def char2 (a : ZMod 2) := bitSign (asBool a)

lemma char2_add (a b : ZMod 2) : char2 (a+b) = char2 a * char2 b := by
  rcases zmod2_cases a with rfl|rfl <;> rcases zmod2_cases b with rfl|rfl <;>
    norm_num [char2,asBool,show (1:ZMod 2)+1=0 by decide]
  rw [decide_eq_false (by decide),bitSign_false]

lemma char2_sum (X : Dual2 V) (S : Finset V) :
    char2 (X (∑ u ∈ S, u)) = ∏ u ∈ S, char2 (X u) := by
  induction S using Finset.induction_on with
  | empty => simp [char2,asBool]
  | @insert x S hx ih => rw [sum_insert hx,prod_insert hx,map_add,char2_add,ih]

lemma orthogonal (v : V) :
    (uniformLaw (Dual2 V)).avg (fun X => char2 (X v)) = if v = 0 then 1 else 0 := by
  split
  · rename_i h
    simp [h,char2,asBool,Law.const]
  · rename_i h
    obtain ⟨Y,hy⟩ := atZero h (1:ZMod 2)
    rw [uniformLaw_eq]
    have he : (∑ X : Dual2 V, char2 (X v)) = -(∑ X : Dual2 V, char2 (X v)) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight Y)]
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro X _
      simp only [Equiv.coe_addRight,LinearMap.add_apply,hy,char2_add]
      simp [char2,asBool]
    exact div_eq_zero_iff.mpr (Or.inl (by linarith))

def active (g : Fin n → V) := (univ.image g).erase 0
def noisyWord (g : Fin n → V) (B : V → Bool) (X : Dual2 V) (j : Fin n) :=
  if g j = 0 then false else xor (asBool (X (g j))) (B (g j))

lemma reduceLabels (g : Fin n → V) (U : Finset (Fin n)) :
    ∃ S ⊆ active g, S.card ≤ U.card ∧
      ∀ B X, monoSign U (noisyWord g B X) =
        ∏ u ∈ S, bitSign (xor (asBool (X u)) (B u)) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,le_rfl,by simp [monoSign]⟩
  | @insert j U hj ih =>
    obtain ⟨S,hs,hc,he⟩ := ih
    rw [card_insert_of_notMem hj]
    by_cases h : g j = 0
    · refine ⟨S,hs,by omega,?_⟩
      intro B X
      unfold monoSign
      rw [prod_insert hj,show noisyWord g B X j = false by simp [noisyWord,h],bitSign_false,one_mul]
      exact he B X
    have ha : g j ∈ active g := mem_erase.mpr ⟨h,mem_image_of_mem _ (mem_univ _)⟩
    by_cases hx : g j ∈ S
    · refine ⟨S.erase (g j), (erase_subset _ _).trans hs,card_erase_le.trans (by omega),?_⟩
      intro B X
      unfold monoSign at *
      rw [prod_insert hj, he B X, ← mul_prod_erase S _ hx]
      rw [show noisyWord g B X j = xor (asBool (X (g j))) (B (g j)) by simp [noisyWord,h],
        ← mul_assoc, bitSign_mul_self, one_mul]
    · refine ⟨insert (g j) S,insert_subset ha hs,by rw [card_insert_of_notMem hx];omega,?_⟩
      intro B X
      unfold monoSign at *
      rw [prod_insert hj, he B X, prod_insert hx]
      simp [noisyWord,h]

open Lean in
run_cmd do
  for nm in #[``char2_add, ``char2_sum, ``orthogonal, ``reduceLabels] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
