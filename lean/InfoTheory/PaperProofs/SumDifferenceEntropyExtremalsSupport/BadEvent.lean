import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Conflicts
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

abbrev WordPair (ι : Type) := (ι → ℤ) × (ι → ℤ)

def badEvent (T : Finset (ι → ℤ)) (s : Bool) (good : Finset (WordPair ι))
    (p : WordPair ι) (a : Seed ι q) : Prop :=
  p ∈ slice T a ×ˢ slice T a ∧ (p.1 = p.2 ∨ p ∉ good ∨ ambiguous (slice T a) s p)

theorem bad_diagonal (T : Finset (ι → ℤ)) (s : Bool) (good : Finset (WordPair ι))
    (x : ι → ℤ) :
    avg (fun a : Seed ι q => if badEvent T s good (x,x) a then (1:ℝ) else 0) ≤ 1/q := by
  refine le_trans (avg_le ?_) (avg_indicator (survives (q := q) x) q (single_count x)).le
  intro a
  split
  next h => rw [if_pos (Finset.mem_filter.mp (Finset.mem_product.mp h.1).1).2]
  split <;> norm_num

theorem bad_atypical {D : ℤ} (hq : D < (q:ℤ)) (T : Finset (ι → ℤ)) (s : Bool)
    (good : Finset (WordPair ι)) {x y : ι → ℤ} (hx : Box D x) (hy : Box D y) (hne : x ≠ y) :
    avg (fun a : Seed ι q => if badEvent T s good (x,y) a then (1:ℝ) else 0) ≤ 1/(q:ℝ)^2 := by
  have h := avg_indicator (fun a : Seed ι q => survives x a ∧ survives y a)
    (q^2) (pair_count hq hx hy hne)
  rw [Nat.cast_pow] at h
  refine le_trans (avg_le ?_) h.le
  intro a
  split
  next he =>
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp he.1
    rw [if_pos ⟨(Finset.mem_filter.mp hu).2,(Finset.mem_filter.mp hv).2⟩]
  split <;> norm_num

theorem bad_good {T : Finset (ι → ℤ)} {D : ℤ} (hq : 2*D^2 < (q:ℤ))
    (hb : ∀ x ∈ T, Box D x) (he : ∀ x ∈ T, ∀ y ∈ T, energy x = energy y)
    (s : Bool) {x y : ι → ℤ} (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y)
    {good : Finset (WordPair ι)} (hp : (x,y) ∈ good) :
    avg (fun a : Seed ι q => if badEvent T s good (x,y) a then (1:ℝ) else 0) ≤
      ((rivals T s (x,y)).card:ℝ)*(1/(q:ℝ)^3) := by
  apply le_trans _ (conflict_mean hq hb he s hx hy hne)
  apply avg_le
  intro a
  split
  next h => exact conflict_pos h.1 ((h.2.resolve_left hne).resolve_left (not_not.mpr hp))
  unfold conflicts
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

open Lean in
run_cmd do
  for n in #[``badEvent, ``bad_diagonal, ``bad_atypical, ``bad_good] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
