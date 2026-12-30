import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertIso
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ZeroError
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertIso
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertRec
open scoped Classical
variable {V K W L t M : ℕ} {D : MultiSourceDAG V K} {E : MultiSourceDAG W L}

namespace Iso
variable (h : Iso D E)
include h in
theorem zero_achievable {R : ℝ} (hR : IsZeroErrorAchievable D R) :
    IsZeroErrorAchievable E R := by
  obtain ⟨hR,N,hN,hc⟩ := hR
  refine ⟨hR,N,hN,fun t ht => ?_⟩
  obtain ⟨F,d,ha,hb,hd,he⟩ := hc t ht
  have hv := h.push_valid F ⟨ha,hb⟩
  refine ⟨h.push F,h.read d,hv.1,hv.2,?_,?_⟩
  · intro v i x m n hs
    exact hd _ _ _ _ _ fun k hk => hs _ (h.origin_at _ _ hk)
  intro m v i hi
  simpa [read,push,Function.comp_def,Iso.symm] using
    he (m ∘ h.message) _ _ ((h.symm.request v i).mp hi)

include h in
theorem zero_capacity : dagZeroErrorCapacity D = dagZeroErrorCapacity E := by
  unfold dagZeroErrorCapacity
  apply congrArg sSup
  ext r
  exact ⟨h.zero_achievable,h.symm.zero_achievable⟩
end Iso

open Lean in
run_cmd do
  for n in #[``Iso.zero_achievable, ``Iso.zero_capacity] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertIso
end
