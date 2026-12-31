module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Multiplicity
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Advantage

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ} {s κ l μ : ℝ}
abbrev spinOutcome (n : ℕ) := Σ k : schurIndex n, spinIndex (width n k)

theorem spin_term (hs : s ∈ Set.Icc (0:ℝ) 1) (hκ : 0 < κ) (hl : 0 ≤ l)
    (hm : 0 ≤ μ) {p : Option Bool → ℝ} (h : p none ≤ μ * l)
    (hk : p (some true) * p (some false) ≤ μ^2 * κ) :
    overlapCoeff (symmetricTilt s) p ≤ μ * l ^ s * κ ^ ((1-s)/2) := by
  rcases hm.eq_or_lt with hμ|hμ
  · subst μ
    simp only [zero_mul] at h ⊢
    rw [overlapCoeff,ite_eq_right (fun hp => not_lt.mpr h (hp none))]
  apply (symmetric_overlap hs (by positivity) (by positivity) h hk).trans_eq
  rw [mul_rpow hm hl, mul_rpow (sq_nonneg _) hκ.le,← rpow_natCast_mul hm,
    show (↑(2:ℕ):ℝ)*((1-s)/2) = 1-s by push_cast; ring]
  calc
    _ = (μ^s * μ^(1-s)) * l^s * κ^((1-s)/2) := by ring
    _ = _ := by rw [← rpow_add hμ,show s+(1-s) = 1 by ring, rpow_one]

theorem spin_binomial (n : ℕ) (hl : 0 ≤ l) :
    ∑ k : schurIndex n, (multiplicity n k:ℝ) * l^k.val ≤ (1+l)^n := by
  calc
    _ ≤ ∑ k : schurIndex n, l^k.val * (n.choose k:ℝ) := by
      refine sum_le_sum fun k _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (pow_nonneg hl _)
    _ ≤ ∑ k ∈ range (n+1), l^k * (n.choose k:ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (f := fun i => l^i*(n.choose i:ℝ))]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
    _ = _ := by rw [add_comm (1:ℝ),add_pow]; simp

/-- The Schur measurement on a qubit, given its standard outcome bounds.
The first state needs only the largest eigenvalue on each spin component. -/
theorem spin_block (ρ : Option Bool → Op (Fin 2))
    (M : spinOutcome n → Op (Fin n → Fin 2)) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hκ : 0 < κ) (hl : 0 ≤ l)
    (h : ∀ y, obs (tensor n (ρ none)) (M y) ≤ (multiplicity n y.1 : ℝ) * l^y.1.val)
    (hk : ∀ y, obs (tensor n (ρ (some true))) (M y) * obs (tensor n (ρ (some false))) (M y)
      ≤ (multiplicity n y.1:ℝ)^2 * κ^n) :
    blockCoeff ρ n (symmetricTilt s) M ≤
      (n+1:ℝ) * (1+l^s)^n * (κ^n:ℝ)^((1-s)/2) := by
  rw [blockCoeff,Fintype.sum_sigma]
  calc
    _ ≤ ∑ k : schurIndex n, (n+1:ℝ) * ((multiplicity n k:ℝ)*(l^s)^k.val) *
        (κ^n:ℝ)^((1-s)/2) := by
      refine sum_le_sum fun k _ => ?_
      have hb : (width n k + 1 : ℝ) ≤ n+1 := by
        gcongr
        exact Nat.sub_le _ _
      calc
        _ ≤ ∑ _ : spinIndex (width n k), (multiplicity n k:ℝ) * (l^k.val:ℝ)^s *
            (κ^n:ℝ)^((1-s)/2) := sum_le_sum fun i _ =>
          spin_term hs (pow_pos hκ n) (pow_nonneg hl _) (Nat.cast_nonneg _) (h ⟨k,i⟩) (hk ⟨k,i⟩)
        _ ≤ _ := by
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
            ← rpow_natCast_mul hl,mul_comm (k.val:ℝ),rpow_mul_natCast hl,← mul_assoc]
          gcongr
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      gcongr
      exact spin_binomial _ (rpow_nonneg hl _)

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
