import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Ranges
import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Exponent
import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.SearchScale
import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Nonvanishing

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



/-- A survivor in the finite search of Proposition 1. All rational tests are
cross-multiplied, with positive denominators. -/
structure Survivor (g h k b d q n r s : ℕ) : Prop where
  gp : 1 ≤ g
  hp : 1 ≤ h
  kp : 1 ≤ k
  bp : 1 ≤ b
  smooth : ∃ u v : ℕ, g = 2^u*3^v
  gmax : g ≤ 460*920^2
  hmax : h ≤ 2301
  relation : 5*k+1 = g*h
  kmax : k < 460*g
  bmax : b ≤ 460*920
  bound : g*b ≤ k*(if 8 ≤ k then 920 else 4140)
  congr : b^2 ≡ h^2 [MOD k]
  gap : d = g*b
  alphabet : (d:ℤ)^2 = (k:ℤ)*(q-1:ℤ)+1
  length : (k:ℤ)*q^2 = 4*(n-2:ℤ)
  qmin : 6 ≤ q
  supp_q : rad d ∣ q
  supp_k : rad d ∣ k-1
  rmin : 1 ≤ r
  lt : r < s
  smax : s ≤ n
  root_r : L q n r = 0
  root_s : L q n s = 0
  gcd : g = Nat.gcd r s
  supp_roots : rad (r*s) ∣ 2*q

/-- The sole finite computation, stated separately to avoid treating its
external verification as a Lean proof. -/
def Exclusion := ∀ g h k b d q n r s, ¬ Survivor g h k b d q n r s

variable {q n r s d k g a b c : ℕ} (H : Params q n r s d k g a b c)
include H


theorem Params.search (hc : (c:ℝ) ≤ (rad (a*b*c):ℝ)^(23/11:ℝ)) :
    ∃ h, Survivor g h k b d q n r s := by
  obtain ⟨h,j,E⟩ := H.normal
  have hw := H.scale.bound_W H.ranges hc
  have e : (g:ℝ)^2 ≤ max (q:ℝ) (25*(k:ℝ)+11) := by
    have hj := H.nonzero E
    have hg := H.positive.1
    have h' : (q:ℤ)-25*k-11 ≠ 0 := by rw [← E.jex]; exact mul_ne_zero (by positivity) hj
    have hd : ((g^2:ℕ):ℤ) ∣ (q:ℤ)-25*k-11 := ⟨j,by push_cast; exact E.jex.symm⟩
    have he' := abs_bound hd h' (v := max (q:ℝ) (25*(k:ℝ)+11))
    rw [← Nat.cast_pow]
    apply he' <;> push_cast
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  obtain ⟨hk,hg,hb,hb'⟩ := H.scale.bounds hw e
  have hk' : k < 460*g := by exact_mod_cast hk
  have hgp := H.positive.1
  have hh : h ≤ 2301 := by
    apply le_of_mul_le_mul_left _ hgp
    rw [E.hex]
    omega
  have bound : g*b ≤ k*(if 8 ≤ k then 920 else 4140) := by
    by_cases he : 8 ≤ k
    · rw [ite_eq_left he]
      rw [ite_eq_left (by exact_mod_cast he : (8:ℝ) ≤ k)] at hb'
      exact_mod_cast hb'
    · rw [ite_eq_right he]
      rw [ite_eq_right (by exact_mod_cast he : ¬(8:ℝ) ≤ k)] at hb'
      exact_mod_cast hb'
  refine ⟨h,hgp,E.hp,H.pk,H.positive.2.2.1,H.smooth_g,by exact_mod_cast hg,hh,
    E.hex.symm,hk',by exact_mod_cast hb,bound,?_,H.gb,H.square,H.len,H.q6,
    rad_dvd (fun _ hp hd => (H.gap_prime hp hd).1),
    rad_dvd (fun _ hp hd => (H.gap_prime hp hd).2),H.pr,H.lt,H.sn,H.lr,H.ls,H.gcd,
    rad_dvd ?_⟩
  · rw [Nat.modEq_iff_dvd]
    push_cast
    exact ⟨-j,by linear_combination -E.bex⟩
  · intro p hp hd
    by_cases h2 : p = 2
    · rw [h2]; exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_right (H.root_prime hp hd h2).1 _

open Lean in
run_cmd do
  for n in #[``Exclusion, ``Params.search] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
