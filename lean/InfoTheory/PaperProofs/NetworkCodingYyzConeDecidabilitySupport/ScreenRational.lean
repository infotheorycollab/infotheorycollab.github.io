import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenPrim
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset CertRec
open scoped Classical
namespace Screening
variable {α : Type} [Primcodable α] (g : Graph)

/-- A signed rational family with a fixed positive denominator function. -/
def At (d : α → ℕ) (x : α → ℝ) := Primrec d ∧ (∀ a, 0 < d a) ∧
  ∃ p q : α → ℕ, Primrec p ∧ Primrec q ∧ ∀ a, x a = ((p a:ℝ)-q a)/d a

namespace At
variable {x y : α → ℝ} {d e : α → ℕ}

theorem frac {p q : α → ℕ} (hp : Primrec p) (hq : Primrec q) :
    At (fun a => q a + 1) (fun a => (p a:ℝ)/(q a+1:ℝ)) :=
  ⟨Primrec.succ.comp hq,fun _ => Nat.succ_pos _,p,fun _ => 0,hp,Primrec.const _,by simp⟩

theorem add (hx : At d x) (hy : At e y) :
    At (fun a => d a * e a) (fun a => x a + y a) := by
  obtain ⟨hd,hd',p,q,hp,hq,hu⟩ := hx
  obtain ⟨he,he',r,s,hr,hs,hv⟩ := hy
  refine ⟨Primrec.nat_mul.comp hd he,fun a => Nat.mul_pos (hd' a) (he' a),
    fun a => p a * e a + r a * d a,fun a => q a * e a + s a * d a,
    Primrec.nat_add.comp (Primrec.nat_mul.comp hp he) (Primrec.nat_mul.comp hr hd),
    Primrec.nat_add.comp (Primrec.nat_mul.comp hq he) (Primrec.nat_mul.comp hs hd),fun a => ?_⟩
  have h := hd' a
  have k := he' a
  dsimp only
  rw [hu,hv]
  push_cast
  field_simp
  <;> ring

theorem le (hx : At d x) (hy : At e y) : PrimrecPred (fun a => x a ≤ y a) := by
  obtain ⟨hd,hd',p,q,hp,hq,hu⟩ := hx
  obtain ⟨he,he',r,s,hr,hs,hv⟩ := hy
  refine ((Primrec.nat_lt.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hq he) (Primrec.nat_mul.comp hr hd))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hp he) (Primrec.nat_mul.comp hs hd))).not).of_eq
    fun a => ?_
  have h := hd' a
  have k := he' a
  rw [hu,hv,not_lt,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← Nat.cast_le (α:=ℝ)]
  push_cast
  constructor <;> intro hle <;> linarith only [hle]

theorem sum {n : α → ℕ} {f : α → ℕ → ℝ} (hn : Primrec n)
    (hf : At (fun a : α × ℕ => d a.1) (fun a => f a.1 a.2)) :
    At d (fun a => ∑ i ∈ range (n a), f a i) := by
  obtain ⟨hd,hd',p,q,hp,hq,h⟩ := hf
  refine ⟨hd.comp (Primrec.id.pair (Primrec.const 0)),fun a => hd' (a,0),
    fun a => ∑ i ∈ range (n a), p (a,i),fun a => ∑ i ∈ range (n a), q (a,i),
    prSum hn hp.to₂,prSum hn hq.to₂,fun a => ?_⟩
  push_cast
  rw [← sum_sub_distrib,Finset.sum_div]
  exact sum_congr rfl (fun i _ => h (a,i))

end At
end Screening

open Lean in
run_cmd do
  for n in #[``Screening.At.frac, ``Screening.At.add, ``Screening.At.le, ``Screening.At.sum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
