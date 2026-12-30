import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Targets

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



theorem small_factor {q d n t : ℕ} (ht : t + 3 = q*d) (hq : q = 5*d+6)
    (htp : 0 < t) (hd : t ∣ 8*q^n) : t ≤ 24 := by
  have odd {p : ℕ} (hp : p.Prime) (h : p ∣ t) (h2 : p ≠ 2) : p ∣ q := by
    have h' : ¬p ∣ 8 := fun he => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2^3 from he)))
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp (h.trans hd)).resolve_left h')
  have hs : ∀ p : ℕ, p.Prime → p ∣ t → p ∣ 6 := by
    intro p hp h
    by_cases h2 : p = 2
    · rw [h2]; decide
    have h3 : p ∣ t+3 := ht.symm ▸ dvd_mul_of_dvd_left (odd hp h h2) d
    exact dvd_mul_of_dvd_right ((Nat.dvd_add_right h).mp h3) 2
  have ht2 : ¬16 ∣ t := by
    intro h
    have h₂ : 2 ∣ q^n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8) (h.trans hd)
    have hq' := Nat.prime_two.dvd_of_dvd_pow h₂
    have : 2 ∣ q*d := dvd_mul_of_dvd_left hq' _
    omega
  have ht3 : ¬9 ∣ t := by
    intro h
    have hq' := odd (by decide : Nat.Prime 3) (by omega) (by decide)
    have hd' : 3 ∣ d := by omega
    have : 9 ∣ q*d := mul_dvd_mul hq' hd'
    omega
  obtain ⟨u,v,hu⟩ := smooth htp hs
  have u3 : u ≤ 3 := by
    by_contra! e
    apply ht2
    rw [hu]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 4 ≤ u by omega)) _
  have v1 : v ≤ 1 := by
    by_contra! e
    apply ht3
    rw [hu]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 3 (show 2 ≤ v by omega)) _
  rw [hu]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) u3)
    (Nat.pow_le_pow_right (by decide : 0 < 3) v1)

variable {q n r s d k g a b c : ℕ} (H : Params q n r s d k g a b c)
include H


theorem Params.nonzero {h : ℕ} {j : ℤ} (E : Normal q d k g b h j) : j ≠ 0 := by
  intro hj
  subst j
  have he := E.jex
  rw [mul_zero] at he
  have hq : q = 25*k+11 := by omega
  have hsq : (d:ℤ)^2 = (5*(k:ℤ)+1)^2 := by
    have h' : (q:ℤ) = 25*k+11 := by exact_mod_cast hq
    linear_combination H.square + (k:ℤ)*h'
  have hd : d = 5*k+1 := by nlinarith
  have hk := H.pk
  have hq' : q = 5*d+6 := by omega
  have hqd : 216 ≤ q*d := Nat.mul_le_mul (show 36 ≤ q by omega) (show 6 ≤ d by omega)
  let t := q*d-3
  have ht : t + 3 = q*d := by unfold t; omega
  have ht' : (t:ℤ)+3 = (q:ℤ)*d := by exact_mod_cast ht
  have hq'' : (q:ℤ) = 5*d+6 := by exact_mod_cast hq'
  have hs : 4*s = d*t := by
    zify
    linear_combination H.right - (q:ℤ)*H.square - hq'' - (d:ℤ)*ht'
  have hdt : t ∣ 4*s := ⟨d,hs.trans (mul_comm _ _)⟩
  have hdv : s ∣ 2*q^n := (dvd_mul_left _ _).trans H.rs
  have hdt' : t ∣ 8*q^n := by
    rw [show 8*q^n = 4*(2*q^n) by ring]
    exact hdt.trans (mul_dvd_mul_left 4 hdv)
  have := small_factor ht hq' (by omega) hdt'
  omega

open Lean in
run_cmd do
  for n in #[``small_factor, ``Params.nonzero] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
