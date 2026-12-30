import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set

/-- A supporting mixture at the first diagonal point of an upper image.
The upper image may have an unbounded boundary. -/
theorem supporting_mixture {S : Set (ℝ × ℝ)} {t : ℝ}
    (hcv : Convex ℝ S) (ht : (t,t) ∈ S)
    (hmin : ∀ z ∈ S, t ≤ max z.1 z.2) :
    ∃ w ∈ Icc (0:ℝ) 1, ∀ z ∈ S, t ≤ w*z.1 + (1-w)*z.2 := by
  have hd : Disjoint (Iio t ×ˢ Iio t) S := by
    apply Set.disjoint_left.mpr
    intro z hz h
    exact (not_lt_of_ge (hmin z h)) (max_lt hz.1 hz.2)
  obtain ⟨f,c,hlo,hhi⟩ := geometric_hahn_banach_open
    ((convex_Iio t).prod (convex_Iio t)) (isOpen_Iio.prod isOpen_Iio) hcv hd
  have hb : ∀ x y : ℝ, x ≤ t → y ≤ t → f (x,y) ≤ c := by
    intro x y hx hy
    have h : closure (Iio t ×ˢ Iio t) ⊆ f ⁻¹' Iic c :=
      closure_minimal (fun z hz => (hlo z hz).le) (isClosed_Iic.preimage f.continuous)
    rw [closure_prod_eq, closure_Iio] at h
    exact h ⟨hx,hy⟩
  let a := f (1,0)
  let b := f (0,1)
  have lin (x y : ℝ) : f (x,y) = x*a + y*b := by
    have he : (x,y) = x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) := by
      simp [Prod.smul_mk, Prod.mk_add_mk]
    rw [he, map_add, map_smul, map_smul]
    rfl
  have htop := hhi _ ht
  rw [lin] at htop
  have ha := hb (t-1) t (by linarith) le_rfl
  have hb' := hb t (t-1) le_rfl (by linarith)
  have hp := hlo (t-1,t-1) ⟨show t-1 < t by linarith,show t-1 < t by linarith⟩
  rw [lin] at ha hb' hp
  have h₁ : 0 ≤ a := by linarith
  have h₂ : 0 ≤ b := by linarith
  have h₃ : 0 < a+b := by linarith
  refine ⟨a/(a+b), ⟨div_nonneg h₁ h₃.le,(div_le_one h₃).mpr (by linarith)⟩, ?_⟩
  rintro ⟨x,y⟩ hz
  have hxy := (hb t t le_rfl le_rfl).trans (hhi _ hz)
  rw [lin, lin] at hxy
  change t ≤ a/(a+b)*x + (1-a/(a+b))*y
  field_simp
  linarith

open Lean in
run_cmd do
  for n in #[``supporting_mixture] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
