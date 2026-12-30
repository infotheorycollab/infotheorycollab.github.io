import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Rival
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open scoped Classical
variable {ι : Type} [Fintype ι] {q : ℕ} [Fact q.Prime]

def conflicts (T : Finset (ι → ℤ)) (s : Bool) (p : (ι → ℤ) × (ι → ℤ)) (a : Seed ι q) :=
  ∑ u ∈ rivals T s p, if survives p.1 a ∧ survives p.2 a ∧ survives u.1 a ∧ survives u.2 a
    then (1:ℝ) else 0

private theorem one_of_mem {β : Type} (S : Finset β) (p : β → Prop)
    [DecidablePred p] {u : β} (hu : u ∈ S) (h : p u) :
    (1:ℝ) ≤ ∑ x ∈ S, if p x then 1 else 0 := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,h⟩⟩)

set_option maxHeartbeats 400000 in
theorem conflict_pos {T : Finset (ι → ℤ)} {s : Bool} {p : (ι → ℤ) × (ι → ℤ)}
    {a : Seed ι q} (hp : p ∈ slice T a ×ˢ slice T a)
    (h : ambiguous (slice T a) s p) : 1 ≤ conflicts T s p a := by
  simp only [ambiguous,Finset.mem_product,slice,Finset.mem_filter] at h hp
  obtain ⟨u,⟨⟨hz,sz⟩,hw,sw⟩,hr⟩ := h
  have hn : u ∈ rivals T s p := by
    simp only [rivals,Finset.mem_filter,Finset.mem_product,Rival]
    exact ⟨⟨hz,hw⟩,hr⟩
  unfold conflicts
  exact one_of_mem (rivals T s p) (fun v => survives p.1 a ∧ survives p.2 a ∧
    survives v.1 a ∧ survives v.2 a) hn ⟨hp.1.2,hp.2.2,sz,sw⟩

theorem conflict_mean {T : Finset (ι → ℤ)} {D : ℤ} (hq : 2*D^2 < (q:ℤ))
    (hb : ∀ x ∈ T, Box D x) (he : ∀ x ∈ T, ∀ y ∈ T, energy x = energy y)
    (s : Bool) {x y : ι → ℤ} (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y) :
    avg (fun a : Seed ι q => conflicts T s (x,y) a) ≤
      ((rivals T s (x,y)).card:ℝ)*(1/(q:ℝ)^3) := by
  unfold conflicts
  rw [avg_sum]
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  rintro ⟨z,w⟩ h
  obtain ⟨hu,hr⟩ := Finset.mem_filter.mp h
  obtain ⟨hz,hw⟩ := Finset.mem_product.mp hu
  exact rival_bound hq (hb x hx) (hb y hy) (hb z hz) (hb w hw)
    (he x hx y hy) (he x hx z hz) (he x hx w hw) hne hr

open Lean in
run_cmd do
  for n in #[``conflicts, ``conflict_pos, ``conflict_mean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
