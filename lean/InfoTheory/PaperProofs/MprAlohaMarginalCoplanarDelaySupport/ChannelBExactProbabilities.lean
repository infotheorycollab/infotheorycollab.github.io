import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelBActualStationary
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeoGeoStationaryRate
import Lean.Util.CollectAxioms

/-! Exact empty and joint-busy probabilities of the actual stationary half-capture law. -/

open Set unitInterval
open scoped ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private def atomTest {X : Type*} [DecidableEq X] (x y : X) : ℝ := if y = x then 1 else 0

private theorem atom_test_unit {X : Type*} [DecidableEq X] (x y : X) :
    atomTest x y ∈ Icc (0 : ℝ) 1 := by
  unfold atomTest
  split <;> norm_num

private theorem atom_expectation {X : Type*} [DecidableEq X] (P : PMF X) (x : X) :
    mprExpectation P (atomTest x) = (P x).toReal := by
  rw [mprExpectation, tsum_eq_single x]
  · simp [atomTest]
  · intro y h
    simp [atomTest, h]

private theorem mpr_pgf_origin (P : PMF (ℕ × ℕ)) :
    mprPairPGF P 0 0 = (P (0,0)).toReal := by
  rw [← atom_expectation]
  unfold mprPairPGF
  congr 1
  funext q
  obtain ⟨x,y⟩ := q
  cases x <;> cases y <;> simp [atomTest, zero_pow, Prod.ext_iff]

private theorem mpr_joint_busy_complement (P : PMF (ℕ × ℕ)) :
    mprExpectation P (fun q => mprBusyTest q.1 * mprBusyTest q.2) =
      1 - ((P.map Prod.fst) 0).toReal - ((P.map Prod.snd) 0).toReal + (P (0,0)).toReal := by
  let f := fun q : ℕ × ℕ => (P q).toReal
  let s := fun q : ℕ × ℕ => f q * atomTest (0 : ℕ) q.1
  let t := fun q : ℕ × ℕ => f q * atomTest (0 : ℕ) q.2
  let u := fun q : ℕ × ℕ => f q * atomTest (0,0) q
  have hf : Summable f := ENNReal.summable_toReal P.tsum_coe_ne_top
  have hs : Summable s := hf.of_nonneg_of_le
    (fun q => mul_nonneg ENNReal.toReal_nonneg (atom_test_unit _ q.1).1)
    (fun q => mul_le_of_le_one_right ENNReal.toReal_nonneg (atom_test_unit _ q.1).2)
  have ht : Summable t := hf.of_nonneg_of_le
    (fun q => mul_nonneg ENNReal.toReal_nonneg (atom_test_unit _ q.2).1)
    (fun q => mul_le_of_le_one_right ENNReal.toReal_nonneg (atom_test_unit _ q.2).2)
  have hu : Summable u := hf.of_nonneg_of_le
    (fun q => mul_nonneg ENNReal.toReal_nonneg (atom_test_unit _ q).1)
    (fun q => mul_le_of_le_one_right ENNReal.toReal_nonneg (atom_test_unit _ q).2)
  have hpoint (q : ℕ × ℕ) :
      f q * (mprBusyTest q.1 * mprBusyTest q.2) = f q - s q - t q + u q := by
    obtain ⟨x,y⟩ := q
    cases x <;> cases y <;> simp [s,t,u,atomTest,mprBusyTest,f] <;> ring
  rw [← atom_expectation (P.map Prod.fst), ← atom_expectation (P.map Prod.snd), ← atom_expectation P,
    mpr_expectation_map _ _ _ (atom_test_unit 0), mpr_expectation_map _ _ _ (atom_test_unit 0)]
  change (∑' q, f q * (mprBusyTest q.1 * mprBusyTest q.2)) =
    1 - (∑' q, s q) - (∑' q, t q) + (∑' q, u q)
  rw [tsum_congr hpoint]
  rw [((hf.sub hs).sub ht).tsum_add hu, (hf.sub hs).tsum_sub ht, hf.tsum_sub hs]
  simp only [f]
  rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, PMF.tsum_coe, ENNReal.toReal_one]

/-- The half-capture marks give each interferer a fair service coin. -/
theorem channel_b_half_mark_marginals :
    let half : I := ⟨1/2, by norm_num, by norm_num⟩
    channelBHalfMarks.map Prod.fst = mprBernoulli half ∧
      channelBHalfMarks.map Prod.snd = mprBernoulli half := by
  intro half
  constructor
  · rw [channelBHalfMarks, PMF.map_comp]
    change (mprBernoulli half).map id = mprBernoulli half
    exact PMF.map_id _
  · ext b
    cases b <;> norm_num [channelBHalfMarks, PMF.map_comp, Function.comp_def, PMF.map_apply,
      mpr_bernoulli_apply, tsum_fintype, Fintype.sum_bool, half]

theorem channel_b_half_actual_probabilities (lam₂ lam₃ : I)
    (h₂ : 0 < (lam₂ : ℝ)) (h₂h : (lam₂ : ℝ) < 1/2)
    (h₃ : 0 < (lam₃ : ℝ)) (h₃h : (lam₃ : ℝ) < 1/2) :
    ∃ π : PMF (ℕ × ℕ), π.bind (channelBHalfKernel lam₂ lam₃) = π ∧
      (π (0,0)).toReal =
        (1 - 2 * (lam₂ : ℝ)) * (1 - 2 * (lam₃ : ℝ)) * (1 - (lam₂ : ℝ) - lam₃) /
          ((1 - (lam₂ : ℝ)) * (1 - (lam₃ : ℝ))) ∧
      mprExpectation π (fun q => mprBusyTest q.1 * mprBusyTest q.2) =
        4 * (lam₂ : ℝ) * lam₃ -
          (lam₂ : ℝ) * lam₃ * (1 - 2 * (lam₂ : ℝ)) * (1 - 2 * (lam₃ : ℝ)) /
            ((1 - (lam₂ : ℝ)) * (1 - (lam₃ : ℝ))) := by
  let half : I := ⟨1/2, by norm_num, by norm_num⟩
  obtain ⟨π, ⟨hπ, hpgf⟩, _⟩ := channel_b_half_actual_stationary lam₂ lam₃ h₂ h₂h h₃ h₃h
  have he : (π (0,0)).toReal = channelB_PGF lam₂ lam₃ 0 0 := by
    rw [← mpr_pgf_origin]
    exact hpgf 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨hf, hs⟩ := channel_b_half_mark_marginals
  have hfst : (π.map Prod.fst).bind (mprGeoGeoKernel lam₂ half) = π.map Prod.fst := by
    calc
      _ = (π.bind (channelBHalfKernel lam₂ lam₃)).map Prod.fst := by
        rw [PMF.bind_map, PMF.map_bind]
        congr 1
        funext q
        exact (mpr_interferer_kernel_fst lam₂ lam₃ channelBHalfMarks half hf q).symm
      _ = _ := by rw [hπ]
  have hsnd : (π.map Prod.snd).bind (mprGeoGeoKernel lam₃ half) = π.map Prod.snd := by
    calc
      _ = (π.bind (channelBHalfKernel lam₂ lam₃)).map Prod.snd := by
        rw [PMF.bind_map, PMF.map_bind]
        congr 1
        funext q
        exact (mpr_interferer_kernel_snd lam₂ lam₃ channelBHalfMarks half hs q).symm
      _ = _ := by rw [hπ]
  have hzero₂ : ((π.map Prod.fst) 0).toReal = 1 - 2 * (lam₂ : ℝ) := by
    have hr := mpr_geo_stationary_rate lam₂ half (π.map Prod.fst) hfst
    dsimp [half] at hr
    linarith
  have hzero₃ : ((π.map Prod.snd) 0).toReal = 1 - 2 * (lam₃ : ℝ) := by
    have hr := mpr_geo_stationary_rate lam₃ half (π.map Prod.snd) hsnd
    dsimp [half] at hr
    linarith
  obtain ⟨_, _, _, h00, h11⟩ := theorem2_part1_rational_pgf h₂ h₂h h₃ h₃h
  refine ⟨π, hπ, he.trans h00, ?_⟩
  rw [mpr_joint_busy_complement, hzero₂, hzero₃, he]
  convert h11 using 1 <;> ring

open Lean Elab Command in
run_cmd do
  for n in [``channel_b_half_mark_marginals, ``channel_b_half_actual_probabilities] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
