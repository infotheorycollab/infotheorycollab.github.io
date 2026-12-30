import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SharedBits
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology InfoTheory.Known

open Finset StrictLinearIipUndecidability
variable {n : ℕ}

/- The representation and coordinate estimates specialize NetworkCodingAlmostEntropicCoRE
   to the shared-bit rays. The inversion step uses the existing Boolean-weight lemma. -/
/-- `phi u B = u(univ) - u(univ \ B)`. -/
def phi (u : Finset (Fin n) → ℝ) (B : Finset (Fin n)) : ℝ := u univ - u (univ \ B)

/-- Möbius coefficients. -/
def lam (u : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card * phi u B

/-- Möbius inversion by the Boolean lattice identity. -/
lemma moebius (f : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    (∑ S ∈ A.powerset, ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S \ T).card * f T) = f A := by
  refine Eq.trans ?_ (sum_booleanWeight f A)
  refine sum_congr rfl fun S _ => sum_congr rfl fun T hT => ?_
  rw [card_sdiff_of_subset (mem_powerset.mp hT)]

lemma r_eq (S A : Finset (Fin n)) : bitRay S A = 1 - if S ⊆ univ \ A then 1 else 0 := by
  unfold bitRay
  have : (A ∩ S).Nonempty ↔ ¬ S ⊆ univ \ A := by
    rw [← not_iff_not, not_nonempty_iff_eq_empty, not_not, subset_sdiff]
    simp [disjoint_iff_inter_eq_empty, inter_comm]
  by_cases h : S ⊆ univ \ A
  · have : ¬ (A ∩ S).Nonempty := by rw [this]; simpa using h
    simp [this, h]
  · have : (A ∩ S).Nonempty := by rw [this]; exact h
    simp [this, h]

/-- Möbius representation: `u = ∑_S lam u S • bitRay S` whenever `u ∅ = 0`. -/
theorem rep (u : Finset (Fin n) → ℝ) (h0 : u ∅ = 0) (A : Finset (Fin n)) :
    ∑ S ∈ (univ : Finset (Fin n)).powerset, lam u S * bitRay S A = u A := by
  simp_rw [r_eq, mul_sub, mul_one, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  have hf : (univ : Finset (Fin n)).powerset.filter (fun S => S ⊆ univ \ A) = (univ \ A).powerset := by
    ext S; simp
  rw [hf]
  unfold lam
  rw [moebius (phi u) univ, moebius (phi u) (univ \ A)]
  unfold phi
  simp [h0, sdiff_sdiff_right_self]

/-- The centre `u₀ A = 2^{|(Fin n)|} - 2^{|(Fin n) \ A|}` (equal to `∑_S bitRay S A`). -/
def u₀ (A : Finset (Fin n)) : ℝ := (2 : ℝ) ^ Fintype.card (Fin n) - 2 ^ (univ \ A).card

lemma phi_u₀ (B : Finset (Fin n)) : phi u₀ B = 2 ^ B.card - 1 := by
  unfold phi u₀
  simp [sdiff_sdiff_right_self]

lemma lam_u₀ {S : Finset (Fin n)} (hS : S.Nonempty) : lam u₀ S = 1 := by
  unfold lam
  simp_rw [phi_u₀, mul_sub, mul_one]
  rw [Finset.sum_sub_distrib]
  have hA : ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card * 2 ^ B.card = 1 := by
    have := Finset.prod_add (fun _ : (Fin n) => (2 : ℝ)) (fun _ => (-1 : ℝ)) S
    simp only [prod_const] at this
    rw [show (2 : ℝ) + -1 = 1 by norm_num, one_pow] at this
    exact (Finset.sum_congr rfl (fun B _ => mul_comm _ _)).trans this.symm
  have hB : ∑ B ∈ S.powerset, (-1 : ℝ) ^ (S \ B).card = 0 := by
    have := Finset.prod_add (fun _ : (Fin n) => (1 : ℝ)) (fun _ => (-1 : ℝ)) S
    simp only [prod_const, one_pow, one_mul] at this
    rw [show (1 : ℝ) + -1 = 0 by norm_num, zero_pow (card_ne_zero.mpr hS)] at this
    rw [← this]
  rw [hA, hB, sub_zero]

/-- Interior ball: within sup-distance `< 2^{-(|(Fin n)|+1)}` of `u₀`, every Möbius coefficient on a
nonempty set is positive, so `u` lies in the open cone spanned by the entropic vectors `bitRay S`. -/
theorem lam_pos (u : Finset (Fin n) → ℝ) {ε : ℝ}
    (hε : ε * 2 ^ (Fintype.card (Fin n) + 1) < 1)
    (hu : ∀ A, |u A - u₀ A| ≤ ε) {S : Finset (Fin n)} (hS : S.Nonempty) : 0 < lam u S := by
  have hdiff : |lam u S - lam u₀ S| ≤ 2 ^ (Fintype.card (Fin n) + 1) * ε := by
    unfold lam
    rw [← Finset.sum_sub_distrib]
    calc |∑ B ∈ S.powerset, ((-1 : ℝ) ^ (S \ B).card * phi u B -
            (-1 : ℝ) ^ (S \ B).card * phi u₀ B)|
        ≤ ∑ B ∈ S.powerset, |(-1 : ℝ) ^ (S \ B).card * phi u B -
            (-1 : ℝ) ^ (S \ B).card * phi u₀ B| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _B ∈ S.powerset, 2 * ε := by
          apply Finset.sum_le_sum; intro B _
          rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          unfold phi
          have h1 := hu univ
          have h2 := hu (univ \ B)
          calc |u univ - u (univ \ B) - (u₀ univ - u₀ (univ \ B))|
              = |(u univ - u₀ univ) - (u (univ \ B) - u₀ (univ \ B))| := by ring_nf
            _ ≤ |u univ - u₀ univ| + |u (univ \ B) - u₀ (univ \ B)| := abs_sub _ _
            _ ≤ 2 * ε := by linarith
      _ = 2 ^ S.card * (2 * ε) := by rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ Fintype.card (Fin n) * (2 * ε) := by
          have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hu ∅)
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact pow_le_pow_right₀ (by norm_num) (card_le_univ S)
      _ = 2 ^ (Fintype.card (Fin n) + 1) * ε := by ring
  rw [lam_u₀ hS] at hdiff
  have := (abs_le.mp hdiff).1
  linarith [mul_comm ε (2 ^ (Fintype.card (Fin n) + 1) : ℝ)]

theorem center_entropic (n : ℕ) : IsEntropicVector n u₀ := by
  have h : (fun A => ∑ S ∈ (univ : Finset (Fin n)).powerset, bitRay S A) = u₀ := by
    funext A
    rw [← rep u₀ (by simp [u₀]) A]
    refine sum_congr rfl fun S _ => ?_
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h,bitRay]
    rw [lam_u₀ h, one_mul]
  rw [← h]
  exact rays_sum _

theorem interiorBall_subset_clGammaStar (u : Finset (Fin n) → ℝ)
    (h0 : u ∅ = 0) {ε : ℝ} (he : ε * 2^(n+1) < 1)
    (hu : ∀ A, |u A-u₀ A| ≤ ε) : InAlmostEntropicCone n u := by
  have h (S : Finset (Fin n)) : 0 ≤ lam u S := by
    rcases S.eq_empty_or_nonempty with hs|hs
    · simp [hs,lam,phi]
    exact (lam_pos u (by simpa using he) hu hs).le
  exact (show (fun A => ∑ S ∈ (univ : Finset (Fin n)).powerset, lam u S * bitRay S A) = u
    from funext (rep u h0)) ▸ rays_cone _ _ h

open Lean in
run_cmd do
  for n in #[``moebius, ``rep, ``lam_pos, ``center_entropic, ``interiorBall_subset_clGammaStar] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
