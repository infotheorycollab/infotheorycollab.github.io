import Mathlib.Tactic.IntervalCases
import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Parameters
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Coprime.Lemmas

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



open Finset

def rad (m : ℕ) := ∏ p ∈ m.primeFactors, p
def bigRad (m : ℕ) := ∏ p ∈ m.primeFactors with 5 ≤ p, p

variable {m v p : ℕ}

theorem rad_pos (m : ℕ) : 0 < rad m :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem bigRad_pos (m : ℕ) : 0 < bigRad m :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

theorem rad_dvd (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ v) : rad m ∣ v := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq he
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr he)
  · exact fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

theorem bigRad_dvd (h : ∀ p : ℕ, p.Prime → p ∣ m → 5 ≤ p → p ∣ v) : bigRad m ∣ v := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq he
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mpr he)
  · intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) hp'

theorem dvd_bigRad (hm : 0 < m) (hp : p.Prime) (hd : p ∣ m) (h5 : 5 ≤ p) :
    p ∣ bigRad m := by
  exact dvd_prod_of_mem (fun x => x) (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp,hd,hm.ne'⟩,h5⟩)

theorem bigRad_coprime (h : ∀ p : ℕ, p.Prime → p ∣ m → 5 ≤ p → ¬p ∣ v) :
    Nat.Coprime (bigRad m) v := by
  apply Nat.coprime_iff_isRelPrime.mpr
  apply IsRelPrime.prod_left
  intro p hp
  obtain ⟨hp,h5⟩ := mem_filter.mp hp
  have h' := Nat.prime_of_mem_primeFactors hp
  exact Nat.coprime_iff_isRelPrime.mp (h'.coprime_iff_not_dvd.mpr
    (h p h' (Nat.dvd_of_mem_primeFactors hp) h5))

theorem prime_small (hp : p.Prime) (h : p < 5) : p = 2 ∨ p = 3 := by
  have := hp.two_le
  interval_cases p <;> norm_num at *
  exact (by decide : ¬ Nat.Prime 4) hp

open Lean in
run_cmd do
  for n in #[``rad, ``bigRad, ``rad_pos, ``bigRad_pos, ``rad_dvd, ``bigRad_dvd, ``dvd_bigRad, ``bigRad_coprime, ``prime_small] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
