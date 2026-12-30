import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenLimit
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenLocal
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetBitOps
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec Metric StrictLinearIipUndecidability
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α]

def read (p : Point) (i : ℕ) := ((p.1.atMask i).value:ℝ) / ((p.2+1:ℕ):ℝ)

lemma at_read {p : α → Point} {i : α → ℕ} (hp : Primrec p) (hi : Primrec i) :
    At (fun a => (p a).2+1) (fun a => read (p a) (i a)) := by
  have hk := IneqCode.prim_atMask.comp (Primrec.fst.comp hp) hi
  exact ⟨Primrec.succ.comp (Primrec.snd.comp hp),fun _ => Nat.succ_pos _,_,_,
    Primrec.fst.comp hk,Primrec.snd.comp hk,fun _ => by simp [read,SignedCode.value]⟩

lemma close_iff (p q : Point) (n : ℕ) {δ : ℝ} (hd : 0 ≤ δ) :
    dist (point n p) (point n q) ≤ δ ↔
    ∀ i < 2^n, read p i ≤ read q i + δ ∧ read q i ≤ read p i + δ := by
  have he (i : Fin (2^n)) (u : Point) : point n u (address n i) = read u i.val := by
    rw [point,Equiv.symm_apply_apply];rfl
  rw [dist_pi_le_iff hd]
  constructor
  · intro h i hi
    have ht := h (address n ⟨i,hi⟩)
    rw [he,he,Real.dist_eq,abs_le] at ht
    dsimp only at ht
    constructor <;> linarith only [ht]
  intro h A
  obtain ⟨i,rfl⟩ := (address n).surjective A
  rw [he,he,Real.dist_eq,abs_le]
  constructor <;> linarith only [h i i.isLt]

lemma pr_close {n : α → ℕ} {p q : α → Point} {k : α → ℕ}
    (hn : Primrec n) (hp : Primrec p) (hq : Primrec q) (hk : Primrec k) :
    PrimrecPred (fun a => dist (point (n a) (p a)) (point (n a) (q a)) ≤ System.mesh (k a)) := by
  have h₁ := at_read (hp.comp (show Primrec (fun x : α × ℕ => x.1) from Primrec.fst)) Primrec.snd
  have h₂ := at_read (hq.comp (show Primrec (fun x : α × ℕ => x.1) from Primrec.fst)) Primrec.snd
  have hd := At.frac (Primrec.const 1) (hk.comp (show Primrec (fun x : α × ℕ => x.1) from Primrec.fst))
  simp only [Nat.cast_one] at hd
  have h0 (l) : 0 ≤ System.mesh l := by unfold System.mesh;positivity
  simp_rw [close_iff _ _ _ (h0 _)]
  apply allLt (CertGadget.p2.comp hn)
  exact (h₁.le (h₂.add hd)).and (h₂.le (h₁.add hd))

end Screening

open Lean in
run_cmd do
  for n in #[``Screening.at_read, ``Screening.close_iff, ``Screening.pr_close] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
