import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Projection

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open Finset
namespace Nested

variable {F G K L : Type} [Field F] [Fintype G] [AddCommGroup G] [Module F G]
  [Fintype K] [AddCommGroup K] [Module F K] [Fintype L] [AddCommGroup L] [Module F L]
  [Fintype (Checks F G K L)]

def decoder (T : Finset G) (A : Checks F G K L) (s : K × L) : G :=
  if h : ∃ w ∈ T, A w = s then h.choose else 0

def hit (T : Finset G) (A : Checks F G K L) (w : G) : ℝ :=
  if decoder T A (A w) = w then 1 else 0

lemma hit_sum (T : Finset G) (A : Checks F G K L) {w : G} (hw : w ∈ T) :
    1 - hit T A w ≤ ∑ z ∈ T.erase w, if A z = A w then (1:ℝ) else 0 := by
  have h : ∃ z ∈ T, A z = A w := ⟨w,hw,rfl⟩
  have hs : decoder T A (A w) ∈ T ∧ A (decoder T A (A w)) = A w := by
    rw [decoder,dif_pos h]
    exact h.choose_spec
  unfold hit
  split
  · rw [sub_self]
    exact sum_nonneg fun _ _ => by split <;> norm_num
  next hn =>
    rw [sub_zero]
    have hi : decoder T A (A w) ∈ T.erase w := mem_erase.mpr ⟨hn,hs.1⟩
    have he := single_le_sum (f:=fun z => if A z = A w then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) hi
    simpa only [hs.2,ite_true] using he

lemma hit_many (T : Finset G) {w : G} (hw : w ∈ T) :
    Fintype.card (Checks F G K L) * (1 - (T.card:ℝ) / Fintype.card (K × L)) ≤
    ∑ A : Checks F G K L, hit T A w := by
  have h := sum_le_sum (s:=univ) fun (A : Checks F G K L) _ => hit_sum T A hw
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_comm] at h
  have hp : (0:ℝ) < Fintype.card (K × L) := by exact_mod_cast Fintype.card_pos
  have ht (i : G) (hi : i ∈ T.erase w) :
      (∑ A : Checks F G K L, if A i = A w then (1:ℝ) else 0) =
        (Fintype.card (Checks F G K L):ℝ)/Fintype.card (K × L) :=
    (eq_div_iff hp.ne').mpr (check_collision (mem_erase.mp hi).1)
  rw [sum_congr rfl ht,sum_const,nsmul_eq_mul] at h
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_erase_le : (T.erase w).card ≤ T.card))
    (show 0 ≤ (Fintype.card (Checks F G K L):ℝ)/Fintype.card (K × L) by positivity)
  simp only [div_eq_mul_inv] at h hm ⊢
  linarith

end Nested

open Lean in
run_cmd do
  for n in #[``Nested.hit_many] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
