import InfoTheory.PaperProofs.CssStabilizerGvBarriersSupport.CssGF
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.AffineOutputLaw
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalSampling
import Mathlib.Logic.Equiv.Fin.Basic

/-! Disjoint prefix blocks preserve the degree budget and add Hamming weights. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc
open Finset
open scoped BigOperators

private abbrev Word (m : ℕ) := BitVector m → ZMod 2

private def prefixOf {t m : ℕ} (x : BitVector (t+m)) : BitVector t :=
  fun i => x (Fin.castAdd m i)

private def suffixOf {t m : ℕ} (x : BitVector (t+m)) : BitVector m :=
  fun i => x (Fin.natAdd t i)

private theorem prefixOf_append {t m : ℕ} (a : BitVector t) (y : BitVector m) :
    prefixOf (Fin.append a y) = a := by
  funext i
  exact Fin.append_left a y i

private theorem suffixOf_append {t m : ℕ} (a : BitVector t) (y : BitVector m) :
    suffixOf (Fin.append a y) = y := by
  funext i
  exact Fin.append_right a y i

noncomputable def prefixWord {t m : ℕ} (a : BitVector t) (f : Word m) : Word (t+m) :=
  fun x => if prefixOf x = a then f (suffixOf x) else 0

private theorem prefix_one_monomial {t m : ℕ} (x : BitVector (t+m)) :
    (∏ i : Fin t, x (Fin.castAdd m i)) = if prefixOf x = 1 then 1 else 0 := by
  split_ifs with hp
  · exact Finset.prod_eq_one fun i _ => congrFun hp i
  · have he : ∃ i : Fin t, x (Fin.castAdd m i) = 0 := by
      by_contra! h
      apply hp
      funext i
      have hbit : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
      exact hbit _ (h i)
    obtain ⟨i,hi⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi

private theorem prefixOne_monomial_mem {t m r : ℕ} {S : Finset (Fin m)}
    (hS : S.card ≤ r) :
    prefixWord (t := t) 1 (rmMonomial m S) ∈ reedMullerCode (t+m) (r+t) := by
  classical
  let P := (Finset.univ : Finset (Fin t)).map (Fin.castAddEmb m)
  let T := S.map (Fin.natAddEmb t)
  have hdis : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    obtain ⟨a,_,ha⟩ := Finset.mem_map.1 hj₁
    obtain ⟨b,_,hb⟩ := Finset.mem_map.1 hj₂
    have he := congrArg Fin.val (ha.trans hb.symm)
    change a.val = t + b.val at he
    omega
  apply Submodule.subset_span
  refine ⟨P∪T,?_ , ?_⟩
  · rw [Finset.card_union_of_disjoint hdis]
    simpa [P,T,add_comm] using Nat.add_le_add_left hS t
  · funext x
    unfold rmMonomial prefixWord
    rw [Finset.prod_union hdis]
    simp only [P,T,Finset.prod_map,Fin.coe_castAddEmb,Fin.natAddEmb_apply, suffixOf]
    rw [prefix_one_monomial]
    split_ifs <;> simp

theorem prefixWord_mem {t m r : ℕ} (a : BitVector t) {f : Word m}
    (hf : f ∈ reedMullerCode m r) : prefixWord a f ∈ reedMullerCode (t+m) (r+t) := by
  classical
  have hOne : prefixWord (t := t) 1 f ∈ reedMullerCode (t+m) (r+t) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨S,hS,rfl⟩
      exact prefixOne_monomial_mem hS
    · have hz : prefixWord (1 : BitVector t) (0 : Word m) = 0 := by
        funext x
        simp [prefixWord]
      rw [hz]
      exact (reedMullerCode (t+m) (r+t)).zero_mem
    · intro f g _ _ h₁ h₂
      convert (reedMullerCode (t+m) (r+t)).add_mem h₁ h₂ using 1
      funext x
      by_cases hx : prefixOf x = (1 : BitVector t) <;> simp [prefixWord, hx]
    · intro b f _ h
      convert (reedMullerCode (t+m) (r+t)).smul_mem b h using 1
      funext x
      by_cases hx : prefixOf x = (1 : BitVector t) <;> simp [prefixWord, hx]
  let v : BitVector (t+m) := Fin.append (fun i => 1+a i) 0
  have hshift := reedMullerCode_comp_translate hOne v
  suffices he : prefixWord a f = fun x => prefixWord (t := t) 1 f (x+v) by rwa [he]
  funext x
  unfold prefixWord
  have htail : suffixOf (x+v) = suffixOf x := by ext i; simp [suffixOf,v]
  have hb : ∀ a b : ZMod 2, a+(1+b)=1 ↔ a=b := by decide
  have hp : prefixOf (x+v) = 1 ↔ prefixOf x = a := by
    simp only [funext_iff, prefixOf,Pi.add_apply,Pi.one_apply,v,Fin.append_left,hb]
  by_cases hx : prefixOf x = a
  · simp only [htail, ite_eq_left hx, ite_eq_left (hp.mpr hx)]
  · simp only [htail, ite_eq_right hx, ite_eq_right (mt hp.mp hx)]

def prefixConcatenate {t m : ℕ} (Q : BitVector t → Word m) : Word (t+m) :=
  fun x => Q (prefixOf x) (suffixOf x)

theorem prefixConcatenate_mem {t m r : ℕ} (Q : BitVector t → Word m)
    (hQ : ∀ a, Q a ∈ reedMullerCode m r) :
    prefixConcatenate Q ∈ reedMullerCode (t+m) (r+t) := by
  classical
  have he : prefixConcatenate Q = ∑ a : BitVector t, prefixWord a (Q a) := by
    funext x
    simp [prefixConcatenate, prefixWord, Finset.sum_apply]
  rw [he]
  exact Submodule.sum_mem _ fun a _ => prefixWord_mem a (hQ a)

theorem prefixConcatenate_injective {t m : ℕ} :
    Function.Injective (prefixConcatenate (t := t) (m := m)) := by
  intro Q Q' h
  funext a y
  simpa only [prefixConcatenate, prefixOf_append, suffixOf_append] using congrFun h (Fin.append a y)

theorem prefixConcatenate_weight {t m : ℕ} (Q : BitVector t → Word m) :
    rmWordWeight (prefixConcatenate Q) = ∑ a : BitVector t, rmWordWeight (Q a) := by
  classical
  unfold rmWordWeight
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← (Fin.appendEquiv t m).sum_comp]
  rw [Fintype.sum_prod_type]
  change (∑ a : BitVector t, ∑ y : BitVector m,
    if Q (prefixOf (Fin.append a y)) (suffixOf (Fin.append a y)) = 1 then (1:ℕ) else 0) = _
  simp only [prefixOf_append, suffixOf_append]

open Lean in
run_cmd do
  for name in #[``prefixWord_mem, ``prefixConcatenate_mem, ``prefixConcatenate_injective,
      ``prefixConcatenate_weight] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
