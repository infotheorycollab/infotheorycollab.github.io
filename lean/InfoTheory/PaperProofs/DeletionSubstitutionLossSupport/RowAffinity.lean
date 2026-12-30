import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Affinity
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Degradation
import InfoTheory.Core.Coding

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
open InfoTheory InfoTheory.Bridge
variable {n : ℕ} {ρ : ℝ} (h : ρ ∈ Set.Ioo (0:ℝ) 1)

noncomputable def row (h : ρ ∈ Set.Ioo (0:ℝ) 1) (x : Word n) :=
  dmcRow ((symm ρ ⟨h.1.le,h.2.le⟩).power n) x

theorem row_pos (x y : Word n) : 0 < (row h x).pmf y := by
  simp only [row,dmcRow,DMC.power]
  apply Finset.prod_pos
  intro i _
  simp only [symm,bsc]
  split <;> linarith [h.1,h.2]

theorem letter (x z : Bool) :
    (∑ y : Bool, √((symm ρ ⟨h.1.le,h.2.le⟩).trans x y) *
      √((symm ρ ⟨h.1.le,h.2.le⟩).trans z y)) =
      if x ≠ z then √(1-ρ^2) else 1 := by
  have ha : 0 ≤ (1-ρ)/2 := by linarith [h.2]
  have hb : 0 ≤ 1-(1-ρ)/2 := by linarith [h.1]
  have he : √((1-ρ)/2)*√(1-(1-ρ)/2) + √(1-(1-ρ)/2)*√((1-ρ)/2) = √(1-ρ^2) := by
    rw [← sqrt_mul ha,← sqrt_mul hb,mul_comm (1-(1-ρ)/2)]
    rw [← two_mul,show 1-ρ^2 = 2^2*((1-ρ)/2 * (1-(1-ρ)/2)) by ring,
      sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  cases x <;> cases z <;> simp [symm,bsc,-Real.sqrt_div',-Real.sqrt_div,mul_self_sqrt ha,mul_self_sqrt hb] <;>
    linarith

theorem row_affinity (x z : Word n) :
    affinity (row h x) (row h z) = √(1-ρ^2) ^ hammingDistVec x z := by
  let W := symm ρ ⟨h.1.le,h.2.le⟩
  have hx (u y : Word n) : √((row h u).pmf y) = ∏ i, √(W.trans (u i) (y i)) :=
    Real.sqrt_prod Finset.univ (fun i _ => W.nonneg (u i) (y i))
  unfold affinity
  simp_rw [hx,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => √(W.trans (x i) y)*√(W.trans (z i) y))]
  unfold W hammingDistVec
  simp_rw [letter h]
  rw [← Finset.prod_filter,Finset.prod_const]

theorem separated_affinity (x z : Word n) (hd : 1 ≤ (hammingDistVec x z:ℝ)*ρ^2) :
    affinity (row h x) (row h z) ≤ exp (-1/2) := by
  rw [row_affinity]
  have hs : √(1-ρ^2) ≤ exp (-(ρ^2)/2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨(exp_pos _).le,?_⟩
    rw [sq (exp _),← exp_add,show -(ρ^2)/2 + -(ρ^2)/2 = -(ρ^2) by ring]
    linarith [add_one_le_exp (-(ρ^2))]
  apply le_trans (pow_le_pow_left₀ (sqrt_nonneg _) hs _)
  rw [← exp_nat_mul]
  exact exp_le_exp.mpr (by linarith)

run_cmd do
  for result in #[``row_pos, ``letter, ``row_affinity, ``separated_affinity] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
