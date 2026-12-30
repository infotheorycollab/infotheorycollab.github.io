import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Radical

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



variable {q n r s d k g a b c : ℕ} (H : Params q n r s d k g a b c)
include H


theorem Params.gap_prime {p : ℕ} (hp : p.Prime) (hd : p ∣ d) :
    p ∣ q ∧ p ∣ k-1 := by
  have hq := hp.dvd_of_dvd_pow (hd.trans H.dd)
  refine ⟨hq,?_⟩
  have h : (p:ℤ) ∣ (k:ℤ)-1 := by
    rw [show (k:ℤ)-1 = k*(q:ℤ)-(d:ℤ)^2 by linear_combination H.square]
    exact dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast hq) _)
      (dvd_pow (by exact_mod_cast hd) (by decide))
  rwa [← Int.natCast_dvd_natCast, Nat.cast_sub H.pk, Nat.cast_one]

theorem Params.root_prime {p : ℕ} (hp : p.Prime) (hrs : p ∣ r*s) (h2 : p ≠ 2) :
    p ∣ q ∧ p ∣ k+8 := by
  have h2' : ¬ p ∣ 2 := fun he => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he)
  have hq := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp (hrs.trans H.rs)).resolve_left h2')
  refine ⟨hq,?_⟩
  have h : (p:ℤ) ∣ (4:ℤ)*(k+8:ℤ) := by
    rw [show (4:ℤ)*(k+8:ℤ) = 4*k*(q:ℤ) - (2*d-6:ℤ)*(2*d+6:ℤ)
      by linear_combination 4 * H.square]
    have ht : (p:ℤ) ∣ k*(q:ℤ)*(q-1:ℤ) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast hq) _) _
    apply dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast hq) _)
    rcases hp.dvd_mul.mp hrs with hr | hs
    · apply dvd_mul_of_dvd_left
      rw [show (2*d-6:ℤ) = k*(q:ℤ)*(q-1:ℤ) - 4*r by linear_combination H.left]
      exact dvd_sub ht (dvd_mul_of_dvd_right (by exact_mod_cast hr) _)
    · apply dvd_mul_of_dvd_right
      rw [show (2*d+6:ℤ) = 4*s - k*(q:ℤ)*(q-1:ℤ) by linear_combination -H.right]
      exact dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast hs) _) ht
  have hd : p ∣ 4*(k+8) := by exact_mod_cast h
  exact (hp.dvd_mul.mp hd).resolve_left fun he =>
    h2' (hp.dvd_of_dvd_pow (n := 2) (by norm_num; exact he))

theorem Params.g6 : g ∣ q-6 := by
  have e : (q:ℤ)-6 = g * ((q:ℤ)*g*b^2-2*b-4*a) := by
    have h := H.left
    have u := H.square
    rw [H.ga,H.gb] at h
    rw [H.gb] at u
    push_cast at h u
    linear_combination h - (q:ℤ)*u
  rw [← Int.natCast_dvd_natCast, Nat.cast_sub H.q6]
  exact ⟨(q:ℤ)*g*b^2-2*b-4*a,by push_cast; exact e⟩

open Lean in
run_cmd do
  for n in #[``Params.gap_prime, ``Params.root_prime, ``Params.g6] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
