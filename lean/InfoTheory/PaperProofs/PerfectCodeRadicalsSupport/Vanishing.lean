import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Targets

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



variable {q n r s d k g a b c : ℕ} (H : Params q n r s d k g a b c)
include H


theorem Params.delta_zero (he : delta q k = 0) : g ≤ 24 := by
  have hq := H.q6
  have hk : 1 < k := by
    have hk' := H.pk
    by_contra! h
    have : k = 1 := by omega
    simp [delta,this] at he
    omega
  have e : (3*d)^2 = (k-1)^2 * (k+9) := by
    zify [H.pk]
    unfold delta at he
    linear_combination 9*H.square + (k:ℤ)*he
  have hd : k-1 ∣ 3*d := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    ⟨k+9,e⟩
  obtain ⟨m,hm⟩ := hd
  have hm' : m^2 = k+9 := by
    rw [hm, mul_pow] at e
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < k-1) _) e
  obtain ⟨h,j,E⟩ := H.normal
  have hh := E.hex
  have h₁ : g ∣ 6*m := by
    have he₁ : (5*k+1)*m = 5*(3*d)+6*m := by
      rw [hm]
      zify [H.pk]
      ring
    have hx : g ∣ 5*(3*d) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ⟨b,H.gb⟩ _) _
    rw [← Nat.dvd_add_right hx, ← he₁, ← hh]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have h₂ : g ∣ 24*11 := by
    have e₂ : 6*(5*k+1) + 24*11 = 5*((6*m)*m) := by
      rw [mul_assoc 6, ← pow_two, hm']
      ring
    have hx : g ∣ 6*(5*k+1) := dvd_mul_of_dvd_right ⟨h,hh.symm⟩ _
    rw [← Nat.dvd_add_right hx,e₂]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h₁ _) _
  have hc : Nat.Coprime 11 g := (by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr
    (H.big_not_g (by decide) (by decide))
  exact Nat.le_of_dvd (by decide) (hc.symm.dvd_of_dvd_mul_right h₂)

open Lean in
run_cmd do
  for n in #[``Params.delta_zero] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
