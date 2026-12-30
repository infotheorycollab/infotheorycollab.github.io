import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Append
import Mathlib.Analysis.Subadditive

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
open InfoTheory.Bridge InfoTheory.Problems.MultiterminalSourceCoding
open Filter Topology
variable {n m : ℕ}

noncomputable def uncodedCost (x : TripleBlock n) : ℝ :=
  blockDist binHamming x.1 x.2.1 + blockDist binHamming x.1 x.2.2

theorem cost_split (hn : 0 < n) (hm : 0 < m) (x : TripleBlock n) (y : TripleBlock m) :
    ((n + m : ℕ) : ℝ) * uncodedCost (appendTriples (x,y)) =
      n * uncodedCost x + m * uncodedCost y := by
  have h₁ : (n : ℝ) ≠ 0 := by positivity
  have h₂ : (m : ℝ) ≠ 0 := by positivity
  have h₃ : (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
  simp only [uncodedCost, appendTriples, appendSides, blockDist, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, Nat.cast_add]
  field_simp
  <;> ring

theorem average_split {A B : Type} [Fintype A] [Fintype B]
    (P : ProbDist A) (Q : ProbDist B) (f : A → ℝ) (g : B → ℝ) :
    (∑ w, (P.prod Q).pmf w * (f w.1 + g w.2)) =
    (∑ x, P.pmf x * f x) + ∑ y, Q.pmf y * g y := by
  simp only [Fintype.sum_prod_type, ProbDist.prod, mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, Q.sum_one, mul_one]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, P.sum_one, one_mul]

theorem append_cost (hn : 0 < n) (hm : 0 < m)
    (P : ProbDist (TripleBlock n)) (Q : ProbDist (TripleBlock m)) :
    ((n + m : ℕ) : ℝ) * blockCost ((P.prod Q).map appendTriples) =
      n * blockCost P + m * blockCost Q := by
  change _ * (∑ x, ((P.prod Q).map appendTriples).pmf x * uncodedCost x) = _
  unfold blockCost
  rw [← sum_pmf_mul_comp (P.prod Q) appendTriples uncodedCost]
  rw [Finset.mul_sum]
  have h (w : TripleBlock n × TripleBlock m) :
      ((n + m : ℕ) : ℝ) * ((P.prod Q).pmf w * uncodedCost (appendTriples w)) =
      (P.prod Q).pmf w * (n * uncodedCost w.1 + m * uncodedCost w.2) := by
    rw [mul_left_comm, cost_split hn hm w.1 w.2]
  simp_rw [h]
  rw [average_split P Q (fun x => n * uncodedCost x) (fun y => m * uncodedCost y)]
  simp only [Finset.mul_sum, uncodedCost]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> ring

theorem phiN_subadditive (σ : ℝ) :
    Subadditive (fun n : ℕ => (n : ℝ) * phiN n σ) := by
  intro n m
  dsimp only
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hp : 0 < (n : ℝ) := by positivity
  have hq : 0 < (m : ℝ) := by positivity
  rw [← sub_le_iff_le_add, mul_comm (n : ℝ), ← div_le_iff₀ hp]
  refine le_csInf (feasible_nonempty n σ) ?_
  rintro d ⟨P,hP,iP,rfl⟩
  rw [div_le_iff₀ hp, sub_le_iff_le_add, add_comm (blockCost P * (n : ℝ)), ← sub_le_iff_le_add,
    mul_comm (m : ℝ), ← div_le_iff₀ hq]
  refine le_csInf (feasible_nonempty m σ) ?_
  rintro e ⟨Q,hQ,iQ,rfl⟩
  rw [div_le_iff₀ hq, sub_le_iff_le_add]
  have hf : blockCost ((P.prod Q).map appendTriples) ∈ feasibleCosts (n+m) σ := by
    refine ⟨_, append_source P Q hP hQ, ?_, rfl⟩
    rw [append_info, Nat.cast_add, add_mul]
    exact add_le_add iP iQ
  have hh := mul_le_mul_of_nonneg_left (csInf_le ⟨0, fun _ hd => feasible_nonneg hd⟩ hf)
    (Nat.cast_nonneg (α := ℝ) (n+m))
  rw [append_cost hn hm] at hh
  unfold phiN
  linarith

theorem phiN_tendsto (σ : ℝ) : Tendsto (fun n => phiN n σ) atTop (𝓝 (phi σ)) := by
  let u := fun n : ℕ => (n : ℝ) * phiN n σ
  have hh : Subadditive u := phiN_subadditive σ
  have hb : BddBelow (Set.range fun n : ℕ => u n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (phiN_nonneg n σ)) (Nat.cast_nonneg _)
  have he (n : ℕ) (hn : 0 < n) : u n / n = phiN n σ := by
    unfold u
    field_simp
  have hlim : hh.lim = phi σ := by
    rw [Subadditive.lim, phi]
    congr 1
    ext d
    constructor
    · rintro ⟨n,hn,rfl⟩
      exact ⟨n, hn, he n hn⟩
    · rintro ⟨n,hn,rfl⟩
      exact ⟨n, hn, he n hn⟩
  rw [← hlim]
  exact (hh.tendsto_lim hb).congr' (eventually_atTop.2 ⟨1, fun n hn => he n hn⟩)

run_cmd do
  for result in [``uncodedCost, ``cost_split, ``average_split, ``append_cost,
      ``phiN_subadditive, ``phiN_tendsto] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
