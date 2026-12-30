import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseMean

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {Ω α β : Type} [Fintype Ω] [Fintype β]

def refines (v : Ω → α) (u : Ω → β) := ∀ x w, v x = v w → u x = u w

def mass (u : Ω → α) (X : Ω → β) (w : Ω) (b : β) :=
  ((cell u w).filter (fun x => X x = b)).card / size u w

lemma mass_nonneg (u : Ω → α) (X : Ω → β) (w : Ω) (b : β) :
    0 ≤ mass u X w b := div_nonneg (Nat.cast_nonneg _) (size_pos _ _).le

lemma mass_const (u : Ω → α) (X : Ω → β) {x w : Ω} (h : u x = u w) :
    mass u X x = mass u X w := by
  funext b
  simp [mass,size,cell,h]

lemma mass_total (u : Ω → α) (X : Ω → β) (w : Ω) : ∑ b, mass u X w b = 1 := by
  unfold mass
  rw [← Finset.sum_div,← Nat.cast_sum,← Finset.card_eq_sum_card_fiberwise
    (show Set.MapsTo X (cell u w) (Finset.univ : Finset β) from fun _ _ => Finset.mem_univ _)]
  exact div_self (size_pos u w).ne'

lemma mass_real (u : Ω → α) (X : Ω → β) (w : Ω) :
    mass u X w (X w) = exp (-z u X w) := by
  have he : (cell u w).filter (fun x => X x = X w) = cell (pair u X) w := by
    ext x; simp [pair]
  rw [mass,he,z,neg_sub,exp_sub,exp_log (size_pos _ _),exp_log (size_pos _ _)]
  rfl

lemma row_mass (u : Ω → α) (X : Ω → β) (q : β → ℝ) (hp : ∀ b, 0 ≤ q b)
    (w : Ω) :
    (∑ x ∈ cell u w, q (X x)/size (pair u X) x) ≤ ∑ b, q b := by
  rw [← Finset.sum_fiberwise_of_maps_to (show Set.MapsTo X (cell u w)
    (Finset.univ : Finset β) from fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_le_sum
  intro b _
  let S := (cell u w).filter (fun x => X x = b)
  have he (x : Ω) (hx : x ∈ S) : q (X x)/size (pair u X) x = q b / S.card := by
    obtain ⟨hu,hb⟩ := Finset.mem_filter.mp hx
    have hh := mem_cell.mp hu
    have hs : cell (pair u X) x = S := by ext y; simp [S,pair,hh,hb]
    rw [size,hs,hb]
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]
  change (S.card:ℝ)*(q b/S.card) ≤ q b
  by_cases h : S.card = 0
  · simpa [h] using hp b
  exact (mul_div_cancel₀ _ (by exact_mod_cast h : (S.card:ℝ) ≠ 0)).le


open Lean in
run_cmd do
  for n in #[``mass_nonneg, ``mass_const, ``mass_total, ``mass_real, ``row_mass] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
