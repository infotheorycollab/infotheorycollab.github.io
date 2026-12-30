import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterLinear

/-! Expurgate the collision set of a random, unrestricted outer map. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
open Finset
open scoped Classical

variable {U V : Type} [Fintype U] [DecidableEq U] [Nonempty U]
    [Fintype V] [AddCommGroup V]

def clash (g : U → V) (x : U) : Prop := ∃ y, y ≠ x ∧ g y = g x

lemma clash_cost (x : U) :
    count (fun g : U → V => clash g x) ≤
      (Fintype.card (U → V):ℝ)*(Fintype.card U / (Fintype.card V:ℝ)) := by
  let E (y : U) (g : U → V) := y ≠ x ∧ g y = g x
  have hh (y : U) : count (E y) ≤ (Fintype.card (U → V):ℝ)*(1/Fintype.card V) := by
    by_cases hy : y = x
    · have hz : count (E y) = 0 := by simp [count,E,hy]
      rw [hz];positivity
    have hs : Function.Surjective (fun g : U → V => g y - g x) := by
      exact fun z => ⟨fun i => if i = x then 0 else z,by simp [hy]⟩
    exact (count_mono (Q:=fun g : U → V => g y - g x = 0)
      (fun _ h => sub_eq_zero.mpr h.2)).trans_eq (zero_fiber (fun _ _ => by simp;abel) hs)
  exact ((count_union E).trans (sum_le_sum (s:=univ) fun y _ => hh y)).trans_eq (by
    rw [sum_const,nsmul_eq_mul,card_univ];ring)

lemma expurgation_cost :
    count (fun g : U → V => (Fintype.card U:ℝ) ≤ 2*count (clash g)) ≤
      (Fintype.card (U → V):ℝ)*(2*Fintype.card U / (Fintype.card V:ℝ)) := by
  have ht := sum_le_sum (s:=univ) (fun x _ => clash_cost (U:=U) (V:=V) x)
  rw [sum_const,nsmul_eq_mul,card_univ] at ht
  simp_rw [count_eq] at ht
  rw [sum_comm] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card U:ℝ) by positivity)
  rw [count_eq,mul_sum]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 2 by norm_num)).trans_eq
    (by ring))
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  split
  · next h => rw [mul_one];rwa [count_eq] at h
  · rw [mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => by split <;> norm_num)

lemma expurgate {C : Type} [Fintype C] {g : U → V} (hc : 2*Fintype.card C ≤ Fintype.card U)
    (hg : ¬ (Fintype.card U:ℝ) ≤ 2*count (clash g)) :
    ∃ e : C ↪ U, Function.Injective (g ∘ e) := by
  let S := univ.filter (fun x => ¬clash g x)
  have hc' : 2*(univ.filter (clash g)).card < Fintype.card U := by
    unfold count at hg
    exact_mod_cast lt_of_not_ge hg
  have h := card_filter_add_card_filter_not (s:=univ) (clash g)
  rw [card_univ] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card C ≤ Fintype.card S by rw [Fintype.card_coe];unfold S;omega)
  refine ⟨e.trans (Function.Embedding.subtype _),?_⟩
  intro x y hxy
  by_contra hn
  exact (mem_filter.mp (e y).property).2 ⟨e x,fun he => hn (e.injective (Subtype.ext he)),hxy⟩

open Lean in
run_cmd do
  for n in #[``clash, ``clash_cost, ``expurgation_cost, ``expurgate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
end
