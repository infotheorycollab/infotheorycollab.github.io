import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.LowRatePrimal

/-! Theorem 5(3) over the DSBS test channels in the printed Lagrangian. -/

open scoped BigOperators
open Set InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-- The exact Lagrangian of a DSBS auxiliary law, in nats. -/
noncomputable def dsbsTestChannelObjective {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    (p lam : ℝ) (Q : ProbDist (Bool × Bool × U₁ × U₂)) : ℝ :=
  Real.log 2 * mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) -
    lam * (∑ u, ∑ v, (margU₁ Q).pmf u * (margU₂ Q).pmf v *
      (|btPosteriorA Q u + rho p * btPosteriorB Q v| + |rho p * btPosteriorA Q u + btPosteriorB Q v|))

/-- The feasible values from finite Berger–Tung auxiliary channels on the DSBS. -/
noncomputable def dsbsTestChannelLagrangianValues (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (lam : ℝ) : Set ℝ :=
  {s | ∃ (k₁ k₂ : ℕ) (Q : ProbDist (Bool × Bool × Fin k₁ × Fin k₂)),
    Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1 ∧
    condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0 ∧
    condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0 ∧
    s = dsbsTestChannelObjective p lam Q }

private lemma dsbsTestChannelObjective_eq {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k₁ k₂ : ℕ} (Q : ProbDist (Bool × Bool × Fin k₁ × Fin k₂))
    (hS : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1)
    (hm₁ : condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0)
    (hm₂ : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0) :
    dsbsTestChannelObjective p lam Q =
      (∑ u, (margU₁ Q).pmf u * phiNats (btPosteriorA Q u)) +
      (∑ v, (margU₂ Q).pmf v * phiNats (btPosteriorB Q v)) -
      (∑ u, ∑ v, (margU₁ Q).pmf u * (margU₂ Q).pmf v *
        psiNats (rho p * btPosteriorA Q u * btPosteriorB Q v)) -
      lam * (∑ u, ∑ v, (margU₁ Q).pmf u * (margU₂ Q).pmf v *
        (|btPosteriorA Q u + rho p * btPosteriorB Q v| + |rho p * btPosteriorA Q u + btPosteriorB Q v|)) := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hpsi (z : ℝ) : Real.log 2 * psiBits z = psiNats z := by
    unfold psiBits psiNats log2
    split_ifs <;> [simp; field_simp [hlog]]
  unfold dsbsTestChannelObjective
  rw [bt_mutualInfo_X1X2_U1U2 hp0 hp1 Q hS hm₁ hm₂]
  congr 1
  unfold phiNats
  simp_rw [mul_sub, mul_add, Finset.mul_sum]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [← hpsi]
    ring

/-- The posterior parametrization preserves the complete set of Lagrangian values. -/
theorem dsbs_test_channel_lagrangian_values_eq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (lam : ℝ) :
    dsbsTestChannelLagrangianValues p hp0 hp1 lam = posteriorLagrangianValues (rho p) lam := by
  ext s
  constructor
  · rintro ⟨k₁, k₂, Q, hS, hm₁, hm₂, rfl⟩
    exact ⟨k₁, k₂, margU₁ Q, margU₂ Q, btPosteriorA Q, btPosteriorB Q,
      btPosteriorA_mem_Icc Q, btPosteriorB_mem_Icc Q, btPosteriorA_mean_zero hp0 hp1 Q hS,
      btPosteriorB_mean_zero hp0 hp1 Q hS, dsbsTestChannelObjective_eq hp0 hp1 Q hS hm₁ hm₂⟩
  · rintro ⟨k₁, k₂, P₁, P₂, a, b, ha, hb, ha0, hb0, rfl⟩
    let Q := btFromPosteriorMeans hp0 hp1 P₁ P₂ a b ha hb ha0 hb0
    obtain ⟨hS, hm₁, hm₂, hP₁, hP₂, haQ, hbQ⟩ := posterior_mean_converse hp0 hp1 P₁ P₂ a b ha hb ha0 hb0
    refine ⟨k₁, k₂, Q, hS, hm₁, hm₂, ?_⟩
    rw [dsbsTestChannelObjective_eq hp0 hp1 Q hS hm₁ hm₂, hP₁, hP₂]
    have hA : (∑ u, P₁.pmf u * phiNats (a u)) = ∑ u, P₁.pmf u * phiNats (btPosteriorA Q u) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rcases (P₁.nonneg u).eq_or_lt with hz | hpos
      · simp [← hz]
      · rw [haQ u hpos]
    have hB : (∑ v, P₂.pmf v * phiNats (b v)) = ∑ v, P₂.pmf v * phiNats (btPosteriorB Q v) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases (P₂.nonneg v).eq_or_lt with hz | hpos
      · simp [← hz]
      · rw [hbQ v hpos]
    have hpair (f : ℝ → ℝ → ℝ) :
        (∑ u, ∑ v, P₁.pmf u * P₂.pmf v * f (a u) (b v)) =
          ∑ u, ∑ v, P₁.pmf u * P₂.pmf v * f (btPosteriorA Q u) (btPosteriorB Q v) := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rcases (P₁.nonneg u).eq_or_lt with hz | hpos
      · rw [← hz]; simp
      · rcases (P₂.nonneg v).eq_or_lt with hz | hpos'
        · rw [← hz]; simp
        · rw [haQ u hpos, hbQ v hpos']
    rw [hA, hB, hpair (fun x y => psiNats (rho p * x * y)),
      hpair (fun x y => |x + rho p * y| + |rho p * x + y|)]

/-- **Theorem 5(3).** The infimum of the test-channel Lagrangian equals the
minimum of the two branch values uniformly near the transition. The two branch
values cross only once in that neighborhood and have the stated quartic remainder. -/
theorem dsbs_test_channel_phase_boundary :
    ∃ δ > 0, ∃ lam₀ > 0,
      (∀ (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2), |rho p - (Real.sqrt 2 - 1)| < δ →
        ∀ lam ∈ Ioo (0 : ℝ) lam₀,
        sInf (dsbsTestChannelLagrangianValues p hp0.le (by linarith) lam) =
          min (G1Branch (rho p) lam) (G2Branch (rho p) lam)) ∧
      ∀ lam ∈ Ioo (0 : ℝ) lam₀, ∃ ρstar : ℝ, |ρstar - (Real.sqrt 2 - 1)| < δ ∧
        G1Branch ρstar lam = G2Branch ρstar lam ∧
        (∀ ρ : ℝ, |ρ - (Real.sqrt 2 - 1)| < δ →
          G1Branch ρ lam = G2Branch ρ lam → ρ = ρstar) ∧
        |ρstar - ((Real.sqrt 2 - 1) + (5 * Real.sqrt 2 / 6 - 1) * lam ^ 2)| ≤ 10 * lam ^ 4 := by
  obtain ⟨δ, hδ, lam₀, hlam₀, hopt, hcross⟩ := dsbs_lagrangian_phase_boundary
  refine ⟨δ, hδ, lam₀, hlam₀, ?_, hcross⟩
  intro p hp0 hp1 hp lam hlam
  rw [dsbs_test_channel_lagrangian_values_eq]
  exact hopt (rho p) hp lam hlam

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
