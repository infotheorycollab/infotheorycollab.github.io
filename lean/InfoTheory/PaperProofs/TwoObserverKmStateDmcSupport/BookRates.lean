import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.BookJoin
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.FullRate

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open InfoTheory.Problems.TwoObserverDmcCapacity Known.Certificates.TwoObserverDmcCapacity
namespace Nested
variable {G : Type} [Fintype G] [AddCommGroup G] {ν : ProbDist G} {r a b A B : ℝ}

theorem Region.below (h : Region ν a b r) (ha : a ≤ A) (hb : b ≤ B)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < r) : IsTwoObserverAchievable (km ν) A B x := by
  refine ⟨hx,fun ε he => eventually_atTop.1 ?_⟩
  let δ := min ε (r-x)
  have hd : 0 < δ := lt_min he (sub_pos.mpr hx')
  have hs : δ ≤ ε := min_le_left _ _
  have ht : δ ≤ r-x := min_le_right _ _
  filter_upwards [h δ hd] with n hn
  obtain ⟨C,hC,hk,hl,hm⟩ := hn
  letI : NeZero (labels (n*x)) := ⟨(lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)).ne'⟩
  have hk' : Fintype.card C.K ≤ labels (n*(A+ε)) :=
    fits (hk.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))))
  have hl' : Fintype.card C.L ≤ labels (n*(B+ε)) :=
    fits (hl.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))))
  have hm' : labels (n*x) ≤ Fintype.card C.X := by
    refine max_le Fintype.card_pos (Nat.floor_le_of_le (le_trans ?_ hm))
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  obtain ⟨enc,o,p,d,hd'⟩ := C.transfer ν hm' hk' hl'
  exact ⟨enc,o,p,d,hd'.trans (by linarith)⟩

theorem Region.lower (h : Region ν a b r) (ha : a ≤ A) (hb : b ≤ B) :
    r ≤ twoObserverCapacity (km ν) A B := by
  have hz := Frontier.capacity_ge ν (isTwoObserverAchievable_zero (km ν) A B)
  by_contra! hh
  obtain ⟨x,hx,hx'⟩ := exists_between hh
  exact hx.not_ge (Frontier.capacity_ge ν (h.below ha hb (hz.trans hx.le) hx'))

theorem Achieves.full (h : Achieves ν a b) :
    Region ν a (log2 (Fintype.card G)+b) (log2 (Fintype.card G)) := by
  intro ε he
  filter_upwards [h ε he] with n hn
  obtain ⟨D,hD,hk,hl⟩ := hn
  refine ⟨Book.full D,hD,hk,?_,?_⟩
  · change (Fintype.card (D.L × Word G n):ℝ) ≤ _
    rw [Fintype.card_prod,Nat.cast_mul,word_size]
    refine le_trans (mul_le_mul_of_nonneg_right hl (by positivity)) ?_
    rw [← Real.rpow_add zero_lt_two]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by right;ring)
  change _ ≤ (Fintype.card (Word G n):ℝ)
  rw [word_size]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
end Nested

open Lean in
run_cmd do
  for n in #[``Nested.Region.below, ``Nested.Region.lower, ``Nested.Achieves.full] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
