import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.Defs

/-!
# Cited External Literature Inputs

Packages external published theorems explicitly cited in `main.tex` / `references.bib`
(exempt from local formalization under §1.6) with explicit non-vacuity witnesses.

This module records the exact rate-2 field size from **Fragouli & Soljanin (2006; 2007,
Thm. 7.3)** and the directed set version of Menger's theorem. Jaggi et al.'s universal bound
`q_min(N, h) ≤ [N]_pp` is proved directly in `DepthBound.lean` from the backward-swap /
forward-avoidance framework.
-/

namespace InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize

/-- Directed vertex-disjoint Menger theorem (Schrijver, *A Course in Combinatorial
Optimization*, Theorem 4.1), with the start set equal to the sources of `Γ`. A cut may
include endpoints, and a vertex belonging to both endpoint sets gives a singleton path. -/
structure DirectedVertexMengerInput : Prop where
  paths : ∀ {N h : ℕ} (Γ : SubtreeDAG N h) (X : Finset (Fin Γ.n)),
    HasVertexDisjointPaths Γ X (kappa Γ X)

/-- External published theorem: **Fragouli & Soljanin (2006), IEEE T-IT 52(3):829–848**
and **Fragouli & Soljanin (2007), Found. Trends Netw. 2(1), Thm. 7.3** (Eq. (1) in `main.tex`):
for every `N ≥ 1`, the exact worst-case minimum field size at rate `h = 2` is
`q_min(N, 2) = min { q prime power | N ≤ q(q+1)/2 }`. -/
structure FragouliSoljaninRate2Input : Prop where
  qMin_rate2 : ∀ N : ℕ, 1 ≤ N →
    qMin N 2 = sInf { q : ℕ | IsPrimePow q ∧ N ≤ q * (q + 1) / 2 }

/-- Exact arithmetic characterization of the Fragouli–Soljanin rate-2 formula for a prime power
`q`: if `(q-1)*q/2 < N ≤ q*(q+1)/2`, then `sInf { q' prime power | N ≤ q'(q'+1)/2 } = q`. -/
lemma fragouli_soljanin_sInf_eq {N q : ℕ} (hq : IsPrimePow q)
    (hlo : (q - 1) * q / 2 < N) (hhi : N ≤ q * (q + 1) / 2) :
    sInf { q' : ℕ | IsPrimePow q' ∧ N ≤ q' * (q' + 1) / 2 } = q := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨hq, hhi⟩
  · refine le_csInf ⟨q, hq, hhi⟩ ?_
    rintro q' ⟨_, hq'⟩
    by_contra hlt
    push_neg at hlt
    have hle : q' ≤ q - 1 := Nat.le_sub_one_of_lt hlt
    have hmul : q' * (q' + 1) ≤ (q - 1) * q := by
      have h1 : q' + 1 ≤ q := hlt
      exact Nat.mul_le_mul hle h1
    have hdiv : q' * (q' + 1) / 2 ≤ (q - 1) * q / 2 := Nat.div_le_div_right hmul
    omega

/-- Non-vacuity sanity check: for `N = 3`, the Fragouli–Soljanin formula evaluates to `2`,
for `N = 5, 6` to `3`, for `N = 10` to `4`, and for `N = q(q+1)/2 - 2` (`q ≥ 4` prime power)
to `q`. -/
lemma fragouli_soljanin_values (hFS : FragouliSoljaninRate2Input) :
    qMin 3 2 = 2 ∧ qMin 5 2 = 3 ∧ qMin 6 2 = 3 ∧ qMin 10 2 = 4 ∧
    (∀ q : ℕ, 4 ≤ q → IsPrimePow q → qMin (q * (q + 1) / 2 - 2) 2 = q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hFS.qMin_rate2 3 (by omega)]
    exact fragouli_soljanin_sInf_eq (Nat.Prime.isPrimePow (by decide)) (by omega) (by omega)
  · rw [hFS.qMin_rate2 5 (by omega)]
    exact fragouli_soljanin_sInf_eq (Nat.Prime.isPrimePow (by decide)) (by omega) (by omega)
  · rw [hFS.qMin_rate2 6 (by omega)]
    exact fragouli_soljanin_sInf_eq (Nat.Prime.isPrimePow (by decide)) (by omega) (by omega)
  · rw [hFS.qMin_rate2 10 (by omega)]
    exact fragouli_soljanin_sInf_eq ⟨2, 2, Nat.prime_two.prime, by omega, by decide⟩ (by omega) (by omega)
  · intro q hq4 hqpp
    have hN1 : 1 ≤ q * (q + 1) / 2 - 2 := by
      have : 20 ≤ q * (q + 1) := by nlinarith
      omega
    rw [hFS.qMin_rate2 _ hN1]
    apply fragouli_soljanin_sInf_eq hqpp
    · have h1 : q * (q + 1) = (q - 1) * q + 2 * q := by
        cases q with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel]; ring
      have h2 : (q - 1) * q / 2 + q = q * (q + 1) / 2 := by
        rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      omega
    · omega

end InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize
