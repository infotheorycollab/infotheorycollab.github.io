import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Smooth

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



variable {q n r s d k g a b c : ℕ} (H : Params q n r s d k g a b c)
include H


theorem Params.X : bigRad (r*s) ∣ k+8 ∧ bigRad (r*s) ∣ q ∧
    Nat.Coprime (bigRad (r*s)) g := by
  exact ⟨bigRad_dvd (fun _ hp hd h5 => (H.root_prime hp hd (by omega)).2),
    bigRad_dvd (fun _ hp hd h5 => (H.root_prime hp hd (by omega)).1),
    bigRad_coprime (fun _ hp _ h5 => H.big_not_g hp h5)⟩

theorem Params.Y : bigRad d ∣ k-1 ∧ bigRad d ∣ q ∧ bigRad d ∣ b ∧ bigRad d ∣ d := by
  exact ⟨bigRad_dvd (fun _ hp hd _ => (H.gap_prime hp hd).2),
    bigRad_dvd (fun _ hp hd _ => (H.gap_prime hp hd).1),
    bigRad_dvd (fun _ hp hd h5 => H.big_gap hp h5 hd),
    bigRad_dvd (fun _ _ hd _ => hd)⟩

theorem Params.coprime : Nat.Coprime (bigRad (r*s)) (bigRad d) := by
  apply bigRad_coprime
  intro p hp hd h5 he
  have hh := Nat.dvd_sub (H.root_prime hp hd (by omega)).2 (he.trans H.Y.1)
  have := H.pk
  rw [show k+8-(k-1) = 9 by omega] at hh
  have := hp.dvd_of_dvd_pow (show p ∣ 3^2 from hh)
  have := Nat.le_of_dvd (by decide) this
  omega

theorem Params.triple_prime {p : ℕ} (hp : p.Prime) (hd : p ∣ a*b*c) :
    p ∣ r*s ∨ p ∣ b := by
  rcases hp.dvd_mul.mp hd with hab|hc
  · rcases hp.dvd_mul.mp hab with ha|hb
    · exact Or.inl (dvd_mul_of_dvd_left (ha.trans ⟨g, H.ga.trans (mul_comm _ _)⟩) _)
    · exact Or.inr hb
  · exact Or.inl (dvd_mul_of_dvd_right (hc.trans ⟨g,H.gc.trans (mul_comm _ _)⟩) _)

theorem Params.support : rad (a*b*c) ≤ 2*q ∧ rad (a*b*c) ≤ 2*(k+8)*b ∧
    rad (a*b*c) ≤ 6*bigRad (r*s)*bigRad d := by
  have hq := H.q6
  obtain ⟨_,_,hb,_,hd⟩ := H.positive
  have hrs := Nat.mul_pos H.pr (H.pr.trans H.lt.le)
  have hb' : b ∣ d := ⟨g,H.gb.trans (mul_comm _ _)⟩
  refine ⟨Nat.le_of_dvd (by positivity) (rad_dvd ?_),
    Nat.le_of_dvd (by positivity) (rad_dvd ?_),
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide) (bigRad_pos _)) (bigRad_pos _))
      (rad_dvd ?_)⟩
  · intro p hp he
    by_cases h2 : p = 2
    · simp [h2]
    rcases H.triple_prime hp he with e|e
    · exact dvd_mul_of_dvd_right (H.root_prime hp e h2).1 _
    · exact dvd_mul_of_dvd_right (H.gap_prime hp (e.trans hb')).1 _
  · intro p hp he
    by_cases h2 : p = 2
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_of_eq h2) _) _
    rcases H.triple_prime hp he with e|e
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (H.root_prime hp e h2).2 _) _
    · exact dvd_mul_of_dvd_right e _
  · intro p hp he
    by_cases h5 : 5 ≤ p
    · rcases H.triple_prime hp he with e|e
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_bigRad hrs hp e h5) _) _
      · exact dvd_mul_of_dvd_right (dvd_bigRad hd hp (e.trans hb') h5) _
    · have h6 : p ∣ 6 := by rcases prime_small hp (by omega) with e|e <;> rw [e] <;> decide
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h6 _) _

open Lean in
run_cmd do
  for n in #[``Params.X, ``Params.Y, ``Params.coprime, ``Params.triple_prime, ``Params.support] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
