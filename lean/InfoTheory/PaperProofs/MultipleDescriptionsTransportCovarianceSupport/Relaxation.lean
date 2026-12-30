import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.MessageBudget

/-! The dependence-constrained binary block problem. Negative arguments are
extended by constancy at zero, solely to express global monotonicity. -/
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance

open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Problems.MultiterminalSourceCoding
open Filter Topology

abbrev Word (n : ℕ) := Fin n → Bool
abbrev TripleBlock (n : ℕ) := Word n × Word n × Word n

noncomputable def blockCost {n : ℕ} (J : ProbDist (TripleBlock n)) : ℝ :=
  ∑ x, J.pmf x * (blockDist binHamming x.1 x.2.1 + blockDist binHamming x.1 x.2.2)

noncomputable def fair : ProbDist Bool := ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num)

theorem fair_pmf (b : Bool) : fair.pmf b = 1 / 2 := by
  cases b <;> norm_num [fair, ProbDist.bernoulli]

def feasibleCosts (n : ℕ) (σ : ℝ) : Set ℝ :=
  {d | ∃ J : ProbDist (TripleBlock n), J.fst = iidDist fair n ∧
    mutualInfo J.snd ≤ (n : ℝ) * max σ 0 ∧ d = blockCost J}

noncomputable def phiN (n : ℕ) (σ : ℝ) : ℝ := sInf (feasibleCosts n σ)
noncomputable def phi (σ : ℝ) : ℝ := sInf {d | ∃ n : ℕ, 0 < n ∧ d = phiN n σ}

theorem feasible_nonempty (n : ℕ) (σ : ℝ) : (feasibleCosts n σ).Nonempty := by
  let P := iidDist fair n
  let R := P.prod P
  refine ⟨blockCost (P.prod R), P.prod R, ?_, ?_, rfl⟩
  · apply probDist_eq_of_pmf
    intro a
    change (P.prod R).fst.pmf a = P.pmf a
    simp [ProbDist.fst, ProbDist.prod, ← Finset.mul_sum, R.sum_one]
  · have h : (P.prod R).snd = R := by
      apply probDist_eq_of_pmf
      intro a
      simp [ProbDist.snd, ProbDist.prod, ← Finset.sum_mul, P.sum_one]
    rw [h, Known.mutualInfo_prod]
    exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)

theorem feasible_nonneg {n : ℕ} {σ d : ℝ} (hd : d ∈ feasibleCosts n σ) : 0 ≤ d := by
  obtain ⟨J, -, -, rfl⟩ := hd
  have h (x y : Word n) : 0 ≤ blockDist binHamming x y :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => binHamming.nonneg _ _)
  exact Finset.sum_nonneg fun x _ => mul_nonneg (J.nonneg x) (add_nonneg (h _ _) (h _ _))

theorem phiN_nonneg (n : ℕ) (σ : ℝ) : 0 ≤ phiN n σ :=
  le_csInf (feasible_nonempty n σ) fun _ h => feasible_nonneg h

theorem phi_le_phiN {n : ℕ} (hn : 0 < n) (σ : ℝ) : phi σ ≤ phiN n σ := by
  refine csInf_le ?_ (show phiN n σ ∈ {d | ∃ k : ℕ, 0 < k ∧ d = phiN k σ} from ⟨n, hn, rfl⟩)
  refine ⟨0, ?_⟩
  rintro d ⟨k, -, rfl⟩
  exact phiN_nonneg _ _

theorem phiN_antitone (n : ℕ) : Antitone (phiN n) := by
  intro x y h
  refine csInf_le_csInf ⟨0, fun _ hd => feasible_nonneg hd⟩ (feasible_nonempty n x) ?_
  rintro d ⟨J, hJ, hm, rfl⟩
  exact ⟨J, hJ, hm.trans (mul_le_mul_of_nonneg_left (max_le_max h le_rfl)
    (Nat.cast_nonneg _)), rfl⟩

theorem phi_antitone : Antitone phi := by
  intro x y h
  refine le_csInf (show {d | ∃ k : ℕ, 0 < k ∧ d = phiN k x}.Nonempty from
    ⟨_, 1, by decide, rfl⟩) ?_
  rintro d ⟨k, hk, rfl⟩
  exact (phi_le_phiN hk y).trans (phiN_antitone k h)

run_cmd do
  for result in [``Word, ``TripleBlock, ``blockCost, ``fair, ``fair_pmf, ``feasibleCosts,
      ``phiN, ``phi, ``feasible_nonempty, ``feasible_nonneg, ``phiN_nonneg, ``phi_le_phiN,
      ``phiN_antitone, ``phi_antitone] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
