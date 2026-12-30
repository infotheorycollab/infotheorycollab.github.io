import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Shortening

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open InfoTheory.Problems.TwoObserverDmcCapacity
namespace Nested
variable {G : Type} [Fintype G] [AddCommGroup G]

/-- A single plan realizes every lower source rate by restricting the
transmitted message to the first m coordinates of a block. -/
theorem realize (ν : ProbDist G) (hc : 2 ≤ Fintype.card G)
    {a b r A B : ℝ} (h : Achieves ν a b) (hr : 0 ≤ r) (hr' : r ≤ log2 (Fintype.card G))
    (ha : a ≤ A) (hb : b+r ≤ B) :
    IsTwoObserverAchievable (km ν) A B r := by
  refine ⟨hr,fun ε he => ?_⟩
  have hε : 0 < ε/2 := by positivity
  refine eventually_atTop.1 ?_
  filter_upwards [h (ε/2) hε,eventual_small (a:=log2 (Fintype.card G)) hε hε]
    with n hplan hn
  obtain ⟨D,hs,hk,hl⟩ := hplan
  obtain ⟨m,hm,hx,hy⟩ := short_length G hc hr hr' n
  have h₁ : Fintype.card D.K ≤ labels (n*(A+ε)) := by
    apply fits
    exact hk.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)))
  have h₂ : Fintype.card (D.L × Word G m) ≤ labels (n*(B+ε)) := by
    apply fits
    rw [Fintype.card_prod,Nat.cast_mul]
    apply (mul_le_mul hl hy (by positivity) (by positivity)).trans
    rw [← Real.rpow_add zero_lt_two]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n),hn.1]
  letI : NeZero (labels (n*r)) := ⟨(lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)).ne'⟩
  obtain ⟨enc,o,p,d,hd⟩ := deterministic_code ν D (shorten G hm)
    (shorten_surjective hm) hx h₁ h₂
  exact ⟨enc,o,p,d,average ν enc o p d fun m => (hd m).trans (by linarith)⟩

theorem primitive (F : Type) [Field F] [Fintype F] [Module F G]
    (ν P : ProbDist G) (hc : 2 ≤ Fintype.card G) :
    let f := Frontier.cost ν P
    let L := log2 (Fintype.card G)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ (enc : Fin (Fintype.card G ^ n) → Word G n)
        (o : Word G n → Fin (labels (n*(f+ε))))
        (p : Word (G × G) n → Fin (labels (n*(L+f-shannonEntropy P+ε))))
        (d : Fin (labels (n*(f+ε))) × Fin (labels (n*(L+f-shannonEntropy P+ε))) →
          Fin (Fintype.card G ^ n)), ∀ m, failure ν enc o p d m ≤ ε := by
  intro f L ε he
  filter_upwards [nested F ν P ε he] with n h
  obtain ⟨D,hs,hk,hl⟩ := h
  have h₂ : Fintype.card (D.L × Word G n) ≤ labels (n*(L+f-shannonEntropy P+ε)) := by
    apply fits
    rw [Fintype.card_prod,Nat.cast_mul,word_size]
    apply (mul_le_mul_of_nonneg_right hl (by positivity)).trans
    rw [← Real.rpow_add zero_lt_two]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    unfold f L
    exact le_of_eq (by ring)
  letI : NeZero (Fintype.card G ^ n) := ⟨pow_ne_zero _ Fintype.card_ne_zero⟩
  have hm : Fintype.card G ^ n ≤ Fintype.card (Word G n) := by
    simp [Word,Fintype.card_fun]
  obtain ⟨enc,o,p,d,hd⟩ := deterministic_code ν D (AddMonoidHom.id (Word G n))
    Function.surjective_id hm (fits hk) h₂
  exact ⟨enc,o,p,d,fun m => (hd m).trans (by linarith)⟩
end Nested

open Lean in
run_cmd do
  for n in #[``Nested.realize, ``Nested.primitive] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
