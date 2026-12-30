import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Model
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}

variable {n b : ℕ}

variable {Ω A I B : Type}

/-- Edge symbols on the old graph, with a supplied value at each old source.
Only values on active edges are read. -/
def OldView (N : MultiSourceDAG V K) (f : Ω → Fin K → I)
    (z : Ω → Fin V → Fin V → B) (v : Fin V) (x y : Ω) :=
  (∀ u, active N u v → z x u v = z y u v) ∧
    (∀ i, N.src i = v → f x i = f y i)

structure Simulates (N : MultiSourceDAG V K) (msg : Ω → Fin K → A)
    (f : Ω → Fin K → I) (z : Ω → Fin V → Fin V → B) (G : Ω → Prop) : Prop where
  causal : ∀ x y u, OldView N f z u x y → ∀ v, active N u v → z x u v = z y u v
  decodes : ∀ v i, N.dem v i = true → ∀ x, G x → ∀ y, G y →
    OldView N f z v x y → msg x i = msg y i

theorem encoder_simulates {e : Encoder N M (units V t)} (hd : Decodes e univ) :
    Simulates N (id : Msg K M → Msg K M) id (fun x u v => (⟨e.send x u v,e.fits x u v⟩ : Fin (2^t)))
      (fun _ => True) := by
  have hv (x y : Msg K M) (u : Fin V)
      (h : OldView N id (fun x i j => (⟨e.send x i j,e.fits x i j⟩ : Fin (2^t))) u x y) :
      view N e.send u x y := by
    refine ⟨fun i => ?_,h.2⟩
    by_cases hi : active N i u
    · exact congrArg Fin.val (h.1 i hi)
    rw [e.off x _ _ hi,e.off y _ _ hi]
  exact ⟨fun x y u h v _ => Fin.ext (e.causal _ _ _ (hv x y u h) v),
    fun v i hi x _ y _ h => hd v i hi x (mem_univ _) y (mem_univ _) (hv x y v h)⟩

open Lean in
run_cmd do
  for n in #[``OldView, ``Simulates.causal, ``Simulates.decodes, ``encoder_simulates] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
