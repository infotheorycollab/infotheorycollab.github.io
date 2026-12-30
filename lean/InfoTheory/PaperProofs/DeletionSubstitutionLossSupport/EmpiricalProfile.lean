import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.AlignmentConverse
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Objective
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory Filter Topology MeasureTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Profile (cells width starts)
variable {b m R L n T : ℕ} [NeZero R] {q ε : ℝ}
noncomputable section

def rankProfile (P : ProbDist (Word n)) (hq : q ∈ Interior) (b m R L : ℕ) [NeZero R] :
    Profile.Prior b m :=
  ⟨∑ y : Word n × Word n, ENNReal.ofReal ((P.prod (masks hq n)).pmf y) •
    Measure.dirac (micro b m R L (extract y.2 y.1)), by
    constructor
    simp only [Measure.finsetSum_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => (P.prod (masks hq n)).nonneg y),
      ProbDist.sum_one,ENNReal.ofReal_one]⟩

theorem rank_integral (P : ProbDist (Word n)) (hq : q ∈ Interior) (f : Profile.Space b m → ℝ) :
    (∫ z, f z ∂(rankProfile P hq b m R L : Measure (Profile.Space b m))) =
      ∑ x, P.pmf x * ∑ v, (masks hq n).pmf v * f (micro b m R L (extract v x)) := by
  simp only [rankProfile,ProbabilityMeasure.coe_mk]
  rw [integral_finsetSum_measure (fun _ _ => (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal ((P.prod (masks hq n)).nonneg _),smul_eq_mul,Fintype.sum_prod_type]
  simp only [ProbDist.prod,mul_assoc,Finset.mul_sum]

def rankDivergence (P : ProbDist (Word n)) (hq : q ∈ Interior) (T R L : ℕ) [NeZero R] :=
  Profile.divergence
    (rankProfile P hq (cells T) (width T) R L : Measure (Profile.Space (cells T) (width T)))
    (Profile.signal (cell T) (DeletionSubstitutionLoss.lag T))

theorem rank_objective (P : ProbDist (Word n)) (hq : q ∈ Interior) (hT : 2 ≤ T) :
    (T:ℝ)*Profile.value T ≤ rankDivergence P hq T R L +
      empiricalCost P hq (starts T) T (cell T) (DeletionSubstitutionLoss.lag T) (width T) R L := by
  obtain ⟨ν,hv,hm⟩ := Profile.value_attained hT
  have hp : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  rw [hv,mul_div_cancel₀ _ hp.ne']
  have h := hm (rankProfile P hq _ _ R L)
  unfold Profile.cost Profile.objective at h
  rw [rank_integral] at h
  exact h

theorem empirical_grid (p : Path) (hT : 2 ≤ T) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior)
      (P : ProbDist (Word (sites p T j))), blockLoss hr hq P ≤ 100*(T:ℝ) →
    (T:ℝ)*Profile.value T ≤
    rankDivergence P hq T (rankSites p T (cells T) j)
      (rankLag p T (cell T) (DeletionSubstitutionLoss.lag T) (cells T) j) +
      (∑ x, P.pmf x * alignment hr hq x) + 2*(T:ℝ)*√(cell T)/DeletionSubstitutionLoss.lag T + ε := by
  have ht : (2:ℝ) ≤ T := by exact_mod_cast hT
  have hp : 0 < (T:ℝ) := by linarith
  have hb : 0 < cells T := by unfold cells; positivity
  have hd : 0 < cell T := by unfold cell; positivity
  have hs : 0 < DeletionSubstitutionLoss.lag T := by unfold DeletionSubstitutionLoss.lag; positivity
  have hm : 1 ≤ width T := by
    have hh : 2 ≤ T^26 := hT.trans (Nat.le_self_pow (by decide) T)
    unfold width
    omega
  have hf (i : Fin (cells T)) : starts T i / T = i.val/(cells T:ℝ) := by
    rw [starts,div_eq_div_iff hp.ne' (Nat.cast_ne_zero.mpr hb.ne')]
    linarith [congrArg (fun x : ℝ => x*i.val) (Profile.grid_size hT).1]
  filter_upwards [alignment_converse p ht hb (Profile.grid_size hT).1 hm hd hs he
    (starts T) (Profile.starts_range hT) hf] with j hj
  intro hr hq P hg
  simp only [add_assoc]
  exact (rank_objective P hq hT).trans (add_le_add le_rfl (by
    simpa only [add_assoc] using hj hr hq P hg))

end

run_cmd do
  for result in #[``rank_integral, ``rank_objective, ``empirical_grid] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
