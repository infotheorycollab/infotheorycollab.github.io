import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitProb
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp

open Set Real Filter Topology Finset
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

/-- d times the probability that the level is empty. -/
def lost (d : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => d * exp (lost d n - d)

def live (d : ℝ) (n : ℕ) := d - lost d n

variable {d : ℝ}
lemma lost_mono (hd : 1 < d) : Monotone (lost d) := by
  have h : 0 < d := by linarith
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => rw [lost,lost]; positivity
  | succ n ih =>
    change d * exp (lost d n - d) ≤ d * exp (lost d (n+1) - d)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) h.le

lemma lost_le (hd : 1 < d) (n : ℕ) : lost d n ≤ pathProb d := by
  induction n with
  | zero => exact (pathProb_mem hd).1.le
  | succ n ih =>
    rw [lost]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : lost d n - d ≤ pathProb d - d))
      (by linarith : 0 ≤ d)).trans_eq (pathProb_eq hd).symm

lemma lost_lim (hd : 1 < d) : Tendsto (lost d) atTop (𝓝 (pathProb d)) := by
  let a := ⨆ n, lost d n
  have ha : a ≤ pathProb d := ciSup_le (lost_le hd)
  have hl : Tendsto (lost d) atTop (𝓝 a) := tendsto_atTop_ciSup (lost_mono hd)
    ⟨pathProb d, forall_mem_range.mpr (lost_le hd)⟩
  have he : a = d * exp (a-d) := tendsto_nhds_unique (hl.comp (tendsto_add_atTop_nat 1))
    (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp (hl.sub_const d)))
  have hp : 0 < a := he.symm ▸ mul_pos (by linarith : 0 < d) (exp_pos _)
  rw [pathProb_unique hd ⟨hp, ha.trans_lt (pathProb_mem hd).2⟩ he]
  exact hl

lemma live_bounds (hd : 1 < d) (n : ℕ) : d - pathProb d ≤ live d n ∧ live d n ≤ d := by
  have h : 0 ≤ lost d n := lost_mono hd (Nat.zero_le n)
  unfold live
  constructor <;> linarith [lost_le hd n]

lemma live_pos (hd : 1 < d) (n : ℕ) : 0 < live d n :=
  (sub_pos.mpr ((pathProb_mem hd).2.trans hd)).trans_le (live_bounds hd n).1

def pois (m : ℝ) (k : ℕ) := exp (-m) * (m^k / k.factorial)

lemma pois_nonneg {m : ℝ} (hm : 0 ≤ m) (k : ℕ) : 0 ≤ pois m k := by
  unfold pois; positivity

lemma pois_tot (m : ℝ) : HasSum (pois m) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp m).mul_left (exp (-m)) using 1
  · rfl
  rw [← exp_eq_exp_ℝ, ← exp_add, neg_add_cancel, exp_zero]

lemma pois_weight (m : ℝ) : HasSum (fun k => pois m (k+2) * ((k:ℝ)+2)) (m * (1-exp (-m))) := by
  have h := ((hasSum_nat_add_iff' 1).mpr (pois_tot m)).mul_left m
  convert h using 1
  · ext k
    unfold pois
    rw [Nat.factorial_succ (k+1), pow_succ m (k+1)]
    push_cast
    field_simp
    ring
  · simp [pois]
lemma pois_mass (m : ℝ) : HasSum (fun k => pois m (k+2)) (1 - exp (-m) * (1+m)) := by
  convert (hasSum_nat_add_iff' 2).mpr (pois_tot m) using 1
  simp [sum_range_succ, pois]
  ring

lemma pois_mass_pos {m : ℝ} (hm : 0 < m) : 0 < 1 - exp (-m) * (1+m) := by
  rw [exp_neg, inv_mul_eq_div]
  exact sub_pos.mpr ((div_lt_one (exp_pos _)).mpr (by linarith [Real.add_one_lt_exp hm.ne']))


run_cmd do
  for result in #[``lost_lim, ``live_bounds, ``live_pos, ``pois_tot, ``pois_weight, ``pois_mass, ``pois_mass_pos] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
