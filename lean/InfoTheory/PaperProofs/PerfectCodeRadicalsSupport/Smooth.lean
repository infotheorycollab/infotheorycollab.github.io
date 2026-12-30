import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Support

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



theorem smooth {m : ℕ} (hm : 0 < m) (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ 6) :
    ∃ u v : ℕ, m = 2^u * 3^v := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h1 : m = 1
    · exact ⟨0,0,by simp [h1]⟩
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd h1
    have he := h p hp hpm
    obtain ⟨l,hl⟩ := hpm
    have hlp : 0 < l := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hl; omega
    have hlt : l < m := by rw [hl]; exact lt_mul_of_one_lt_left hlp hp.one_lt
    have hd : l ∣ m := by rw [hl]; exact dvd_mul_left _ _
    obtain ⟨u,v,hv⟩ := ih l hlt hlp (fun w hw hw' => h w hw (hw'.trans hd))
    rcases hp.dvd_mul.mp (show p ∣ 2*3 from he) with h2|h3
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      refine ⟨u+1,v,?_⟩
      rw [hl,hv,this,pow_succ]
      ring
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h3
      refine ⟨u,v+1,?_⟩
      rw [hl,hv,this,pow_succ]
      ring

variable {q n r s d k g a b c : ℕ} (H : Params q n r s d k g a b c)
include H


theorem Params.smooth_prime {p : ℕ} (hp : p.Prime) (hg : p ∣ g) : p ∣ 6 := by
  have hq := (H.gap_prime hp (hg.trans ⟨b,H.gb⟩)).1
  have h := Nat.dvd_sub hq (hg.trans H.g6)
  rwa [Nat.sub_sub_self H.q6] at h

theorem Params.smooth_g : ∃ u v : ℕ, g = 2^u * 3^v :=
  smooth H.positive.1 fun _ => H.smooth_prime

theorem Params.big_not_g {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : ¬p ∣ g := by
  intro he
  rcases hp.dvd_mul.mp (show p ∣ 2*3 from H.smooth_prime hp he) with h|h <;>
    have := Nat.le_of_dvd (by decide) h <;> omega

theorem Params.big_gap {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hd : p ∣ d) : p ∣ b := by
  rw [H.gb] at hd
  exact (hp.dvd_mul.mp hd).resolve_left (H.big_not_g hp h5)

open Lean in
run_cmd do
  for n in #[``smooth, ``Params.smooth_prime, ``Params.smooth_g, ``Params.big_not_g, ``Params.big_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
