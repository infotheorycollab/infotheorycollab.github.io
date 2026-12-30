import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Exclusion

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



open Known Finset

variable {q n r s d k g a b c : ℕ} {C : Finset (Word q n)}

theorem Perfect.volume (hc : 2 ≤ C.card) :
    L q n 0 = 2*((1+n*(q-1)+n.choose 2*(q-1)^2 : ℕ):ℤ) := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  have he : L q n 0 = 2*((hammingBall x 2).card:ℤ) := by
    have h' := ball_sum ∅ x x
    rw [← Finset.sum_filter] at h'
    simpa [K,atom,hammingBall] using h'.symm
  rw [he,card_hammingBall]
  simp [Finset.sum_range_succ]

theorem Params.n_ge_five (H : Params q n r s d k g a b c) : 5 ≤ n := by
  have h : 36 ≤ (k:ℤ)*q^2 :=
    mul_le_mul (by exact_mod_cast H.pk : (1:ℤ) ≤ k)
      (pow_le_pow_left₀ (by decide) (by exact_mod_cast H.q6 : (6:ℤ) ≤ q) 2)
      (by decide) (by positivity)
  have := H.len
  omega

theorem Perfect.odd (hc : 2 ≤ C.card) (H : Params q n r s d k g a b c)
    (hq : ¬ 2 ∣ q) : 2 ∣ r*s ∧ ¬4 ∣ r*s := by
  have e := root_product H.q6 H.lt H.lr H.ls
  rw [Perfect.volume hc] at e
  have e' : q^2*(r*s) = 2*(1+n*(q-1)+n.choose 2*(q-1)^2) := by
    rw [← mul_assoc]
    exact_mod_cast e
  have hd : 2 ∣ q^2*(r*s) := by rw [e']; exact dvd_mul_right _ _
  refine ⟨(Nat.prime_two.dvd_mul.mp hd).resolve_left
    (fun h => hq (Nat.prime_two.dvd_of_dvd_pow h)),?_⟩
  intro h4
  have he : 2 ∣ q^n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (h4.trans H.rs)
  exact hq (Nat.prime_two.dvd_of_dvd_pow he)

open Lean in
run_cmd do
  for n in #[``Perfect.volume, ``Params.n_ge_five, ``Perfect.odd] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
