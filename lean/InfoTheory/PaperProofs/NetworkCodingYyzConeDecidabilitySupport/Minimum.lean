import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenPrim
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability Finset CertRec
open scoped Classical
namespace NaturalMatroid
variable {α : Type} [Primcodable α]

def minimum (n : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ range (f 0), if ∀ j < n, i < f j then 1 else 0

theorem least {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) :
    IsLeast (f '' Set.Iio n) (minimum n f) := by
  obtain ⟨j,hj,h⟩ := exists_min_image (range n) f ⟨0,mem_range.mpr hn⟩
  have he : (range (f 0)).filter (fun i => ∀ b < n, i < f b) = range (f j) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    exact ⟨fun k => k.2 _ (mem_range.mp hj),fun k =>
      ⟨k.trans_le (h 0 (mem_range.mpr hn)),fun a ha => k.trans_le (h a (mem_range.mpr ha))⟩⟩
  rw [minimum,← sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]
  refine ⟨⟨j,mem_range.mp hj,rfl⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact h a (mem_range.mpr ha)

theorem prim_minimum {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun x => minimum (n x) (f x) := by
  unfold minimum
  apply Screening.prSum (hf.comp Primrec.id (Primrec.const 0))
  unfold Primrec₂
  apply Primrec.ite _ (Primrec.const 1) (Primrec.const 0)
  apply allLt (hn.comp Primrec.fst)
  exact Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst)
    (hf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

end NaturalMatroid

open Lean in
run_cmd do
  for n in #[``NaturalMatroid.least, ``NaturalMatroid.prim_minimum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
