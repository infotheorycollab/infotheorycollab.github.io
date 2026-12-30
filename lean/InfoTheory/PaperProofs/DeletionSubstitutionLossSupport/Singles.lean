import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PairAverage
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Penalty

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory InfoTheory.Bridge
variable {n : ℕ} {q : ℝ}

theorem pair_rate (hq : q ∈ Interior) : 2*q*(1-q) ∈ Interior := by
  constructor
  · exact mul_pos (mul_pos (by norm_num) hq.1) (sub_pos.mpr hq.2)
  nlinarith [sq_nonneg (q-1/2)]

def toggle (u : Word n) : Equiv.Perm (Word n) :=
  ⟨fun v i => u i ^^ v i,fun v i => u i ^^ v i,
    by intro v; funext i; simp, by intro v; funext i; simp⟩

theorem toggle_count (u v : Word n) : (singles (u,toggle u v)).card = count v := by
  unfold singles
  rw [Finset.card_filter,Bridge.count_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (if u i ≠ (u i ^^ v i) then 1 else 0) = _
  cases hu : u i <;> cases hv : v i <;> simp

theorem toggle_mass (hq : q ∈ Interior) (v : Word n) :
    ∑ u, pairWeight hq (u,toggle u v) = (masks (pair_rate hq) n).pmf v := by
  let P := ProbDist.bernoulli q hq.1.le hq.2.le
  change (∑ u : Word n, (∏ i, P.pmf (u i)) * ∏ i, P.pmf (u i ^^ v i)) =
    ∏ i, (ProbDist.bernoulli _ (pair_rate hq).1.le (pair_rate hq).2.le).pmf (v i)
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => P.pmf b * P.pmf (b ^^ v i))]
  apply Finset.prod_congr rfl
  intro i _
  cases hv : v i <;> simp [P,ProbDist.bernoulli] <;> ring

theorem single_law (hq : q ∈ Interior) (f : ℕ → ℝ) :
    ∑ p : Pair n, pairWeight hq p * f (singles p).card =
      ∑ v, (masks (pair_rate hq) n).pmf v * f (count v) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ u : Word n, ∑ v, pairWeight hq (u,toggle u v) * f (count v) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← Equiv.sum_comp (toggle u) (fun v => pairWeight hq (u,v) * f (singles (u,v)).card)]
      simp_rw [toggle_count]
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul,toggle_mass]

run_cmd do
  for result in #[``pair_rate, ``toggle_count, ``toggle_mass, ``single_law] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
