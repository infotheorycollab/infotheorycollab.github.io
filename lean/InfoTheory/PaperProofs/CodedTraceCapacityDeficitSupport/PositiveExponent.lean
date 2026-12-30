import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.TraceArimoto
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Radius
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel Filter Topology

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem renyiRow_tendsto (W : DMC X Y) (Q : ProbDist Y)
    (hs : ∀ x y, 0 < W.trans x y → 0 < Q.pmf y) (x : X) :
    Tendsto (fun α => renyiRow W Q α x) (𝓝[>] 1)
      (𝓝 ((∑ y, W.trans x y * Real.log (W.trans x y / Q.pmf y)) / Real.log 2)) := by
  let M (α : ℝ) := renyiMoment W Q α x
  have hm : M 1 = 1 := by
    simp only [M, renyiMoment, Real.rpow_one, weighted_ratio W Q hs, W.sum_one]
  have hd : HasDerivAt M (∑ y, W.trans x y * Real.log (W.trans x y / Q.pmf y)) 1 := by
    unfold M renyiMoment
    apply HasDerivAt.fun_sum
    intro y _
    by_cases hz : W.trans x y = 0
    · rw [hz, zero_mul]
      refine (hasDerivAt_const (1:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds (by norm_num : (0:ℝ)<1)] with a ha
      simp [Real.zero_rpow ha.ne']
    have hw := (W.nonneg _ _).lt_of_ne (Ne.symm hz)
    have hr := div_pos hw (hs x y hw)
    have h := ((hasDerivAt_id' (1:ℝ)).const_rpow hr).const_mul (Q.pmf y)
    rw [Real.rpow_one, mul_one, mul_comm (Real.log _), ← mul_assoc, weighted_ratio W Q hs] at h
    exact h
  have hlog := (hd.log (by rw [hm]; norm_num)).div_const (Real.log 2)
  rw [hm, div_one] at hlog
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hlog).2
  refine ht.congr' (Eventually.of_forall fun a => ?_)
  rw [slope_def_field]
  simp only [hm, Real.log_one, zero_div, sub_zero]
  rfl

/-- A capacity-achieving output gives a strictly positive exponent above capacity. -/
theorem positive_exponent [Nonempty X] (W : DMC X Y) {m : ℕ} (hm : 0 < m)
    {R : ℝ} (hR : W.capacity / m < R) :
    ∃ P : ProbDist X, W.mutualInfo P = W.capacity ∧
      (∀ x y, 0 < W.trans x y → 0 < (W.joint P).snd.pmf y) ∧
      ∃ α : ℝ, 1 < α ∧ 0 < (α-1)/α * (R - renyiMaximum W (W.joint P).snd α / m) := by
  obtain ⟨P,hP,hs,hK⟩ := capacity_output_radius W
  let Q := (W.joint P).snd
  have hm' := (show (0:ℝ) < m by exact_mod_cast hm)
  have hg : ∀ᶠ α in 𝓝[>] (1:ℝ), ∀ x, renyiRow W Q α x < R * m := by
    apply eventually_all.mpr
    intro x
    have hkl := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr (hK x)
    exact (renyiRow_tendsto W Q hs x).eventually
      (gt_mem_nhds (hkl.trans_lt ((div_lt_iff₀ hm').mp hR)))
  obtain ⟨α, ha, hx⟩ := ((eventually_mem_nhdsWithin).and hg).exists
  change 1 < α at ha
  refine ⟨P,hP,hs,α,ha,mul_pos (div_pos (sub_pos.mpr ha) (by linarith)) (sub_pos.mpr ?_)⟩
  apply (div_lt_iff₀ hm').mpr
  exact (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun x _ => hx x

theorem trace_strong_converse (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (T : ℕ)
    {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : (traceDMC q hq hq' T m).capacity / m < R) :
    ∃ E : ℝ, 0 < E ∧ ∀ n : ℕ, m ≤ n → ∀ (M : Type) [Fintype M] [Nonempty M]
      (e : M ↪ (Fin n → Bool)) (D : DMC (Fin T → Trace n) M),
      R ≤ log2 (Fintype.card M) / n →
      1 - decoderError (traceDMC q hq hq' T n) e D ≤ (2:ℝ) ^ ((m:ℝ) - E * n) := by
  obtain ⟨P, _, hs, α, ha, hE⟩ := positive_exponent (traceDMC q hq hq' T m) hm hR
  exact ⟨_, hE, fun _ hn _ _ _ e D h => trace_arimoto q hq hq' T hm hn e D _ hs ha h⟩

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``renyiRow_tendsto, ``positive_exponent, ``trace_strong_converse] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
