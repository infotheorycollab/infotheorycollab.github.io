import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Normalize

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



def delta (q k : ℕ) : ℤ := 9*(q:ℤ) - (k-1:ℤ)*(k+8:ℤ)

theorem natAbs_iff {x : ℕ} {u : ℤ} : x ∣ u.natAbs ↔ (x:ℤ) ∣ u :=
  Int.natCast_dvd_natCast.symm.trans Int.dvd_natAbs

variable {q n r s d k g a b c : ℕ} (H : Params q n r s d k g a b c)
include H


theorem Params.X_dvd {h : ℕ} {j : ℤ} (E : Normal q d k g b h j) :
    (bigRad (r*s):ℤ) ∣ 169*j - 21*(h:ℤ)^2 := by
  have h₁ : (g:ℤ)*h = 5*(k:ℤ)+1 := by exact_mod_cast E.hex
  have e : (g:ℤ)^2 * (169*j - 21*(h:ℤ)^2) =
      169*(q:ℤ) - (k+8:ℤ)*(525*k+235:ℤ) := by
    linear_combination 169*E.jex - 21*(g*h+5*k+1:ℤ)*h₁
  rw [← natAbs_iff]
  apply (H.X.2.2.pow_right 2).dvd_of_dvd_mul_left
  rw [← Int.natAbs_natCast (g^2), ← Int.natAbs_mul, natAbs_iff, Nat.cast_pow, e]
  exact dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast H.X.2.1) _)
    (dvd_mul_of_dvd_left (by exact_mod_cast H.X.1) _)

theorem Params.Y_dvd {h : ℕ} {j : ℤ} (E : Normal q d k g b h j) :
    (bigRad d:ℤ) ∣ (h:ℤ)^2+j := by
  rw [show (h:ℤ)^2+j = (b:ℤ)^2 - ((k:ℤ)-1)*j by linear_combination -E.bex]
  have e : (bigRad d:ℤ) ∣ (k:ℤ)-1 := by
      rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub H.pk]
      exact_mod_cast H.Y.1
  exact dvd_sub (dvd_pow (by exact_mod_cast H.Y.2.2.1) (by decide))
    (dvd_mul_of_dvd_left e _)

theorem Params.squared : ((bigRad (r*s) * bigRad d ^ 2 : ℕ):ℤ) ∣ delta q k := by
  rw [← natAbs_iff]
  apply (H.coprime.pow_right 2).mul_dvd_of_dvd_of_dvd
  · rw [natAbs_iff]
    exact dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast H.X.2.1) _)
      (dvd_mul_of_dvd_right (by exact_mod_cast H.X.1) _)
  · rw [natAbs_iff, Nat.cast_pow]
    have e : (bigRad d:ℤ) ∣ (k:ℤ)-1 := by
      rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub H.pk]
      exact_mod_cast H.Y.1
    rw [show delta q k = (k+8:ℤ)*(d:ℤ)^2 - (k-1:ℤ)*(k+9:ℤ)*q by
      unfold delta
      linear_combination -(k+8:ℤ)*H.square]
    apply dvd_sub
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by exact_mod_cast H.Y.2.2.2) _) _
    · rw [pow_two]
      exact mul_dvd_mul (dvd_mul_of_dvd_left e _) (by exact_mod_cast H.Y.2.1)

open Lean in
run_cmd do
  for n in #[``delta, ``natAbs_iff, ``Params.X_dvd, ``Params.Y_dvd, ``Params.squared] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
