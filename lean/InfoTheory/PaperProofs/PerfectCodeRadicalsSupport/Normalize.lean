import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Products

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



structure Normal (q d k g b h : ℕ) (j : ℤ) : Prop where
  hp : 1 ≤ h
  hex : g*h = 5*k+1
  jex : (g:ℤ)^2*j = (q:ℤ)-25*k-11
  bex : (b:ℤ)^2 = (h:ℤ)^2 + (k:ℤ)*j
  de : (d:ℤ)^2 = (k:ℤ)*(q-1:ℤ)+1

variable {q n r s d k g a b c : ℕ} (H : Params q n r s d k g a b c)
include H


theorem Params.normal : ∃ h j, Normal q d k g b h j := by
  obtain ⟨l,hl⟩ := H.g6
  have e : (q:ℤ)-6 = g*(l:ℤ) := by
    zify [H.q6] at hl
    exact hl
  have f := H.square
  rw [H.gb] at f
  push_cast at f
  have hd : g ∣ 5*k+1 := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    refine ⟨(g:ℤ)*b^2-k*l,?_⟩
    linear_combination -f - (k:ℤ)*e
  obtain ⟨h,hh⟩ := hd
  have he : (g:ℤ)*h = 5*(k:ℤ)+1 := by exact_mod_cast hh.symm
  have hp : 1 ≤ h := by by_contra! he; simp [show h = 0 by omega] at hh
  let j := (h:ℤ)*l - 5*(b:ℤ)^2
  have je : (g:ℤ)^2*j = (q:ℤ)-25*k-11 := by
    unfold j
    linear_combination (g:ℤ)*l*he - ((5:ℤ)*k+1)*e - 5*f
  refine ⟨h,j,hp,hh.symm,je,?_,H.square⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (g:ℤ) ≠ 0 from by exact_mod_cast H.positive.1.ne'))
  linear_combination f - (g*h+5*k+1:ℤ)*he - (k:ℤ)*je

open Lean in
run_cmd do
  for n in #[``Params.normal] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
