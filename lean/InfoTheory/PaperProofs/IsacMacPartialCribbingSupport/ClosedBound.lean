import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Penalty
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Drop
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
abbrev Point := ℝ × ℝ × ℝ × ℝ

def total (x : Point) := x.1+x.2.1
def distortion (x : Point) := x.2.2.1 + x.2.2.2

namespace Process
variable {L : Type} [Fintype L] {t : ℕ} (P : Process L t)

def fits (x : Point) :=
  total x ≤ P.E (fun l => binary (P.p t l) + binary (P.q t l)) ∧
  P.E (fun l => err (P.p t l) (P.q t l)) ≤ distortion x

def priced (a : ℝ) :=
  P.E (P.value t) + a * P.E (fun l => excess (P.p t l) (P.q t l)) ≤ starRate

theorem estimate {a ε k : ℝ} (hk : 0 ≤ k)
    (hb : ∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Icc (0:ℝ) 1,
      residual a p q ≤ ε + k*err p q)
    {x : Point} (hx : P.fits x) (hp : P.priced a) :
    total x + a/32 ≤ starRate + ε + k*distortion x := by
  have h : P.E (fun l => binary (P.p t l) + binary (P.q t l) +
        (a/8)*(P.p t l * P.q t l)) ≤
      P.E (fun l => P.value t l + a*excess (P.p t l) (P.q t l) +
        (ε + k*err (P.p t l) (P.q t l))) := by
    apply P.mono
    intro l _
    have hl := hb _ (P.rangeP t l) _ (P.rangeQ t l)
    unfold residual at hl
    unfold value
    linarith only [hl]
  rw [P.add (fun l => binary (P.p t l)+binary (P.q t l)),P.scale,P.cross t le_rfl,
    P.add (fun l => P.value t l + a*excess (P.p t l) (P.q t l)),
    P.add (P.value t),P.scale,P.add (fun _ => ε),P.const,P.scale] at h
  unfold priced at hp
  linarith only [hx.1,h,hp,mul_le_mul_of_nonneg_left hx.2 hk]

end Process

def relaxed (a : ℝ) : Set Point :=
  {x | ∃ (t n : ℕ) (P : Process (Fin n) t), P.fits x ∧ P.priced a}

theorem closed_bound {a : ℝ} (ha : 0 ≤ a) {r s : ℝ}
    (hx : (r,s,0,0) ∈ closure (relaxed a)) :
    r+s + a/32 ≤ starRate := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨k,hk,h⟩ := penalty ha he
  have hc : IsClosed {x : Point | total x + a/32 ≤ starRate+ε+k*distortion x} := by
    unfold total distortion
    exact isClosed_le (by fun_prop) (by fun_prop)
  have hs : relaxed a ⊆ {x : Point | total x + a/32 ≤ starRate+ε+k*distortion x} := by
    rintro x ⟨t,n,P,hP,hq⟩
    exact P.estimate hk h hP hq
  simpa [total,distortion] using closure_minimal hs hc hx

open Lean in
run_cmd do
  for n in #[``Process.estimate, ``closed_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
