import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColRank
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertLPMain
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
variable {n : ℕ} {D : System n} {h : Finset (Fin n) → ℝ}

namespace System
def linearRates (D : System n) : Set ℝ :=
  {r | ∃ x, IsPolymatroid n x ∧ D.independent x ∧ D.deterministic x ∧ D.positiveRank x r}
def linearOptimum (D : System n) := sSup D.linearRates
end System

lemma poly_convert {h : Space n} (hp : IsPolymatroid n h) : Poly h where
  empty_eq_zero := hp.1
  mono _ _ := hp.2.1 _ _
  submod := hp.2.2

lemma poly_scale {Z : Type} [DecidableEq Z] {u : Finset Z → ℝ} (hu : Poly u)
    {a : ℝ} (ha : 0 ≤ a) : Poly (fun S => a * u S) where
  empty_eq_zero := by rw [hu.empty_eq_zero,mul_zero]
  mono _ _ h := mul_le_mul_of_nonneg_left (hu.mono h) ha
  submod A B := by
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (hu.submod A B) ha

open Finset
namespace Gadget
variable [NeZero n]
namespace Col
variable (w : Label n → ℕ)

variable {g : Space n} {d : ℕ}

theorem shannon (hw : ∀ z, 0 < w z) (hg : IsPolymatroid n g)
    (hd : ∀ z, (w z:ℝ) = d * weight g z) :
    (Dag.system (dag w)).linearOptimum = 1 := by
  obtain ⟨u,hu,hc,hi,hl,hs⟩ := CertLP.weighted g (poly_convert hg)
  let v := fun A => (d:ℝ) * u A
  have hv := poly_scale hu (Nat.cast_nonneg (α:=ℝ) d)
  have hv' (z) : v {z} = w z := by rw [hd,← hc]
  have hi' : v (univ.image src) = ∑ A : Part n, (w (src A):ℝ) := by
    simp only [v,hi,mul_sum,hd]
    rfl
  have h1 : 1 ∈ (Dag.system (dag w)).linearRates := by
    exact ⟨mapped w v,Expansion.pulled_poly w v _ hv,independent w v hv hw hv' hi',
      local_rank w v hv hw (fun z => (hv' z).le) (fun x => by simp [v,hl x]),
      feasible w v hv hw hv' (fun p => by simp [v,hs p])⟩
  have hm : IsGreatest (Dag.system (dag w)).linearRates 1 := by
    refine ⟨h1,?_⟩
    rintro r ⟨x,hx,hi,_,hf⟩
    exact rate_le w hw hx hi hf
  exact hm.csSup_eq

end Col
end Gadget

open Lean in
run_cmd do
  for n in #[``System.linearRates, ``System.linearOptimum, ``poly_convert, ``poly_scale, ``Gadget.Col.shannon] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
