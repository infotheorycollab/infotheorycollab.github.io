import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Rates
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.LinearCore
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Gadget
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

variable {F : Type} [Field F] {k : ℕ}

abbrev JointBlock (F : Type) (K k : ℕ) := (Fin k → F) × Block F K k

def JoinedLinear (N : MultiSourceDAG V K) (i : Fin K) (F : Type) [Field F] (k t : ℕ) :=
  ∃ (Y : JointBlock F K k →ₗ[F] Block F K t)
    (e : JointBlock F K k →ₗ[F] GraphWord V t F)
    (w : Fin 7 → JointBlock F K k →ₗ[F] (Fin t → F)),
    RelayHub N Prod.snd Y e (fun _ => True) ∧
      Butterfly i Prod.fst Prod.snd Y
        ⟨w 0,w 1,w 2,w 3,w 4,w 5,w 6⟩ (fun _ => True)

theorem freeze_first {i : Fin K} (h : JoinedLinear N i F k t) :
    HubLinear N F k t := by
  obtain ⟨Y,e,w,hy,_⟩ := h
  let a : Block F K k →ₗ[F] JointBlock F K k := LinearMap.inr F _ _
  exact ⟨Y.comp a,e.comp a,fun x y j he => hy.extra j (a x) trivial (a y) trivial he,
    fun x y u hv => hy.causal (a x) (a y) u hv,
    fun v j hd x _ y _ hv => hy.decodes v j hd (a x) trivial (a y) trivial hv⟩

abbrev LinearClass := (F : Type) → [Field F] → ℕ → ℕ → Prop

def VectorRate (C : LinearClass) (R : ℝ) :=
  ∃ (F : Type) (fld : Field F) (_ : Fintype F) (k t : ℕ), 0 < t ∧ @C F fld k t ∧ R = (k:ℝ)/t

theorem joined_le_hub (N : MultiSourceDAG V K) (i : Fin K) :
    capacity (VectorRate (JoinedLinear N i)) ≤ capacity (VectorRate (HubLinear N)) := by
  apply capacity_mono
  rintro _ ⟨F,f,hf,k,t,ht,h,rfl⟩
  letI := f
  exact ⟨F,f,hf,k,t,ht,freeze_first h,rfl⟩

open Lean in
run_cmd do
  for n in #[``JointBlock, ``JoinedLinear, ``freeze_first, ``LinearClass, ``VectorRate, ``joined_le_hub] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
