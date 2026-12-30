import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Recover
import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Rates
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingZeroErrorVsVanishingError
variable {V K M t : ℕ} {N : MultiSourceDAG V K}
variable {cap : Edge V} {e : Encoder N M cap}

open Filter

def edge (e : Encoder N M (units V t)) (x : Msg K M) (u v : Fin V) : Fin (2^t) :=
  ⟨e.send x u v,e.fits x u v⟩

def decode (e : Encoder N M (units V t)) (S : Finset (Msg K M)) (hM : 0 < M)
    (v : Fin V) (i : Fin K) (z : Fin V → Fin (2^t)) (x : Msg K M) :=
  recover e S v i (fun w => (z w).val) x hM

theorem exact_model (N : MultiSourceDAG V K) (R : ℝ) :
    Exact (Free (N := N)) R ↔ IsZeroErrorAchievable N R := by
  constructor
  · rintro ⟨hr,h⟩
    obtain ⟨n,hn⟩ := eventually_atTop.1 h
    refine ⟨hr,n+1,by omega,?_⟩
    intro t ht
    obtain ⟨e,_,he⟩ := hn t (by omega)
    have hm : 0 < messages t R := by unfold messages; omega
    refine ⟨edge e,decode e univ hm,e.off,?_,?_,?_⟩
    · intro x y u hw hi v
      exact Fin.ext (e.causal x y u ⟨fun w => congrArg Fin.val (hw w),hi⟩ v)
    · intro v i z x y hxy
      exact recover_local e univ v i _ x y hm hxy
    intro x v i hd
    exact recover_correct he (mem_univ x) hd hm
  rintro ⟨hr,n,_,h⟩
  refine ⟨hr,?_⟩
  filter_upwards [eventually_ge_atTop n] with t ht
  obtain ⟨f,d,hoff,hf,hl,hd⟩ := h t ht
  let e : Encoder N (messages t R) (units V t) :=
    ⟨fun x u v => (f x u v).val,hoff,fun x u v => (f x u v).isLt,
      fun x y u h v => congrArg Fin.val (hf x y u (fun w => Fin.ext (h.1 w)) h.2 v)⟩
  refine ⟨e,trivial,?_⟩
  intro v i hi x _ y _ hxy
  have hw : (fun w => f x w v) = fun w => f y w v := funext fun w => Fin.ext (hxy.1 w)
  have hx := hd x v i hi
  rw [hw,hl v i _ x y hxy.2,hd y v i hi] at hx
  exact hx.symm

open Lean in
run_cmd do
  for n in #[``edge, ``decode, ``exact_model] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
