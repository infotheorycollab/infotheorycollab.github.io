import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.CovariantRates

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace CQ
variable {G X Y : Type} {d : ℕ} [Fintype G] [Nonempty G] [Fintype Y] [nx : Nonempty X]
variable {N : Channel X Y d} (a : Action N G)

def sums (R : Set Rate) := (fun r : Rate => r.1+r.2) '' R

include nx

lemma lower_cap (h : Achieve a) {C : ℝ} (hc : C ∈ upperBounds (sums (capacity N))) :
    log2 d + regularized N ≤ C := by
  rw [← le_sub_iff_add_le']
  refine csSup_le (normalized_ne N) ?_
  rintro _ ⟨n,hn,rfl⟩
  have hn' : 0 < n := hn
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn')]
  apply csSup_le (scores_ne N n)
  rintro _ ⟨A,inst,p,xs,rfl,rfl⟩
  have hv := hc (Set.mem_image_of_mem _ (achieve a h p xs hn').1)
  change S p (block (first N) xs) / xs.length +
    (xs.length * log2 d - S p (block (second N) xs)) / xs.length ≤ C at hv
  rw [← add_div,div_le_iff₀ (Nat.cast_pos.mpr hn')] at hv
  unfold score
  linarith

lemma lower_marton (h : Achieve a) {C : ℝ} (hc : C ∈ upperBounds (sums (marton N))) :
    log2 d + Γ N 1 ≤ C := by
  rw [← le_sub_iff_add_le']
  apply csSup_le (scores_ne N 1)
  rintro _ ⟨A,inst,p,xs,hx,rfl⟩
  have hv := hc (Set.mem_image_of_mem _ ((achieve a h p xs (by omega)).2 hx))
  change S p (block (first N) xs) +
    (xs.length * log2 d - S p (block (second N) xs)) ≤ C at hv
  rw [hx,Nat.cast_one] at hv
  unfold score
  linarith

theorem covariant (h : Achieve a) (hc : CodingLaws N) (hr : RegularInputs N)
    (ht : tagLaw (X:=X)) (hs : log2 d ∈ upperBounds (outputs N))
    (hk : ∀ (A : Type) [Fintype A] (p : ProbDist A), RegisterLaws p) :
    IsLUB (sums (capacity N)) (log2 d + regularized N) ∧
    IsLUB (sums (marton N)) (log2 d + Γ N 1) := by
  refine ⟨⟨?_,fun _ => lower_cap a h⟩,⟨?_,fun _ => lower_marton a h⟩⟩
  · rintro _ ⟨r,hx,rfl⟩
    exact sum_capacity N hc hr ht hs hx
  rintro _ ⟨r,hx,rfl⟩
  exact marton_upper N hr hk hs hx

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.covariant] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
