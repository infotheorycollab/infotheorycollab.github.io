module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Site

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]
variable {A : Op J} {n : ℕ}
variable {R S η ε : ℝ} {a : J → ℂ}

omit [DecidableEq J] in
theorem concentration {q : J → ℝ} (hq : law q) (f : J → ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : (Fin n → J) → ℝ) (c : ℝ), 0 ≤ c →
      (∀ i, g i ≤ 1) → (∀ i, n*η ≤ |total (centered q f) i| ∨ g i ≤ c) →
      average (mass q) g ≤ c + ε := by
  let V := ∑ j, q j * centered q f j ^ 2
  have ht : Tendsto (fun n : ℕ => V / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < ε*η^2 by positivity)),
    eventually_gt_atTop 0] with n hn h₀ g c hc hg he
  have hn' : 0 < (n:ℝ) := by positivity
  have hv : V ≤ ε*η^2*n := (div_le_iff₀ hn').mp hn.le
  have hi i : (g i - c) * ((n:ℝ)*η)^2 ≤ (total (centered q f) i)^2 := by
    rcases he i with h|h
    · apply le_trans (mul_le_of_le_one_left (sq_nonneg _) (by linarith [hg i] : g i - c ≤ 1))
      exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (sq_abs _)
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)).trans (sq_nonneg _)
  have hh := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hi i) ((mass_law hq n).1 i))
  simp only [← mul_assoc,← sum_mul,mul_sub,sum_sub_distrib,(mass_law hq n).2,
    one_mul,second_moment hq (centered_sum hq f)] at hh
  apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)*η)^2 by positivity)
  unfold average
  unfold V at hv
  linarith only [hh,mul_le_mul_of_nonneg_left hv hn'.le]

theorem good_typical (D : Spectral A) (ha : star a ⬝ᵥ a = 1) (hR : R < Q D.hamiltonian a)
    {c : ℝ} (hc : c < 1) :
    ∀ᶠ n : ℕ in atTop, c ≤ Q (D.good n R) (copies n a) := by
  let q := weights (D.Uᴴ *ᵥ a)
  have hq : law q := D.weights_law ha
  rw [Spectral.hamiltonian,Spectral.functional_eval] at hR
  filter_upwards [concentration hq D.energyLevel (sub_pos.mpr hR) (sub_pos.mpr hc)]
    with n hn
  let g : (Fin n → J) → ℝ := Spectral.flag (total D.energyLevel) (n*R)
  have hg : ∀ i, 1 - g i ≤ 1 := fun i => by unfold g Spectral.flag; split <;> norm_num
  have hh := hn _ 0 le_rfl hg (fun i => by
    unfold g Spectral.flag
    split
    · exact Or.inr (by norm_num)
    · exact Or.inl (le_trans (by rw [centered_total]; unfold q; linarith) (neg_le_abs _)))
  simp only [average,mul_sub,mul_one,sum_sub_distrib,(mass_law hq n).2] at hh
  rw [Spectral.good,Spectral.functional_eval]
  simp only [Spectral.lift,← tensor_adjoint,tensor_vec,average,copies_weights]
  unfold g q at hh
  linarith

theorem resolvent_small (D : Spectral A) (hp : ∀ j, 0 < D.s j) (ha : star a ⬝ᵥ a = 1)
    (hR : Q D.hamiltonian a < R) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Q (resolvent (exp (n*R)) (tensor n A))⁻¹ (copies n a) ≤ ε := by
  let q := weights (D.Uᴴ *ᵥ a)
  have hq : law q := D.weights_law ha
  rw [Spectral.hamiltonian,Spectral.functional_eval] at hR
  obtain ⟨S,hs,hr⟩ := exists_between hR
  have hc : 0 < ε/2 := by positivity
  filter_upwards [concentration hq D.energyLevel (sub_pos.mpr hs) hc,
    strict_absorb (sub_pos.mpr hr) (ε/2)⁻¹] with n hn h
  rw [mul_zero,exp_zero,inv_mul_lt_iff₀ hc,mul_one] at h
  let g (i : Fin n → J) := (1 + exp (n*R) * mass D.s i)⁻¹
  have hg i : g i ≤ 1 := by
    have hm := mass_nonneg D.nonneg i
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hh := hn g _ hc.le hg (fun i => by
    by_cases hi : n*S ≤ total D.energyLevel i
    · exact Or.inl (le_trans (by rw [centered_total]; unfold q; linarith) (le_abs_self _))
    right
    unfold g
    rw [D.mass_energy hp,← exp_add]
    refine le_trans ?_ h.le
    rw [neg_mul,exp_neg]
    exact inv_anti₀ (exp_pos _) ((exp_le_exp.mpr (by linarith : n*(R-S) ≤
      n*R + -total D.energyLevel i)).trans (le_add_of_nonneg_left zero_le_one))
    )
  rw [D.tensor_resolvent a (exp_pos _).le]
  simp only [div_eq_mul_inv]
  exact hh.trans_eq (by ring)

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
