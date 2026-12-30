import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.HardPair
import InfoTheory.Solutions.TraceReconstructionWorstCaseSupport.CatalogBridge

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel Filter Topology

theorem log_budget_tendsto :
    Tendsto (fun ε : ℝ => log2 (1/ε)) (𝓝[>] 0) atTop := by
  simpa only [one_div, log2, Function.comp_def] using
    (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).atTop_div_const
      (Real.log_pos (by norm_num : (1:ℝ)<2))

theorem hardLength_half {ε : ℝ} (h : 16 ≤ log2 (1/ε)) :
    log2 (1/ε) ≤ 2 * (hardLength ε:ℝ) := by
  let L := log2 (1/ε)
  change 16 ≤ L at h
  have hp : 0 < L := by linarith
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hl8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
  have ht := Real.log_le_sub_one_of_pos (show 0 < L/8 by positivity)
  rw [Real.log_div hp.ne' (by norm_num), hl8] at ht
  have hu : log2 L ≤ L/2 - 1 := by
    apply (div_le_iff₀ hl).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (show 0 ≤ L/2-4 by linarith))
      (sub_nonneg.mpr (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]))]
  change L ≤ 2 * (⌊L-log2 L⌋₊:ℝ)
  linarith [Nat.lt_floor_add_one (L-log2 L)]

theorem hardLength_tendsto : Tendsto hardLength (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [log_budget_tendsto.eventually_ge_atTop 16,
    log_budget_tendsto.eventually_ge_atTop (2*(n:ℝ))] with ε h₁ h₂
  have h := h₂.trans (hardLength_half h₁)
  exact_mod_cast (show (n:ℝ) ≤ hardLength ε by linarith)

variable (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
include hq hq'

noncomputable def minSingleTV (m : ℕ) :=
  let W := deletionDMC q hq hq' m
  sInf {r : ℝ | ∃ a b : Fin m → Bool, a ≠ b ∧ r = tvDistance (dmcRow W a) (dmcRow W b)}

theorem minSingleTV_attained {m : ℕ} (hm : 0 < m) :
    ∃ u v : Fin m → Bool, u ≠ v ∧ ∀ T : ℕ,
      let W := traceDMC q hq hq' T m
      tvDistance (dmcRow W u) (dmcRow W v) ≤ (T:ℝ) * minSingleTV q hq hq' m := by
  classical
  let W := deletionDMC q hq hq' m
  let s := Finset.univ.filter (fun p : (Fin m → Bool) × (Fin m → Bool) => p.1 ≠ p.2)
  have hs : s.Nonempty := by
    refine ⟨(fun _ => false,fun _ => true),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact fun h => Bool.false_ne_true (congrFun h ⟨0,hm⟩)
  obtain ⟨⟨u,v⟩,h,hmin⟩ := Finset.exists_min_image s
    (fun p => tvDistance (dmcRow W p.1) (dmcRow W p.2)) hs
  have hne : u ≠ v := (Finset.mem_filter.mp h).2
  have he : minSingleTV q hq hq' m = tvDistance (dmcRow W u) (dmcRow W v) := by
    apply IsLeast.csInf_eq
    refine ⟨⟨u,v,hne,rfl⟩,?_⟩
    rintro _ ⟨a,b,hab,rfl⟩
    exact hmin (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩)
  refine ⟨u,v,hne,fun T => ?_⟩
  rw [he]
  have hb := TraceReconstructionLowerBound.batch_l1_le (W.trans u) (W.trans v)
    (W.nonneg u) (W.nonneg v) (W.sum_one u) (W.sum_one v) T
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
    (mul_left_comm _ _ _)

def SmallSingleTV : Prop :=
  ∀ K : ℝ, 0 < K → Tendsto (fun n : ℕ => (n:ℝ)^K * minSingleTV q hq hq' n) atTop (𝓝 0)

/-- The qualitative hypothesis excludes every fixed polylogarithmic budget,
and the same comparison yields a strict block capacity gap. -/
theorem qualitative_exclusion (h : SmallSingleTV q hq hq') {K A : ℝ} (hk : 0 < K) (ha : 0 < A) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : ℕ, (T:ℝ) ≤ A * (log2 (1/ε))^K →
      (∀ S, Feasible q hq hq' ε S → T < S) ∧
      (traceDMC q hq hq' T (hardLength ε)).capacity / hardLength ε < 1 - ε := by
  have hb := (h K hk).comp hardLength_tendsto
  have hp : 0 < A * (2:ℝ)^K := by positivity
  filter_upwards [eventually_mem_nhdsWithin, (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)).filter_mono
    nhdsWithin_le_nhds, log_budget_tendsto.eventually_ge_atTop 16,
    hb.eventually (gt_mem_nhds (show 0 < (1/4)/(A*(2:ℝ)^K) by positivity))]
    with ε he he' hl hh
  intro T ht
  obtain ⟨u,v,hne,hTV⟩ := minSingleTV_attained q hq hq' (hardLength_bounds he he').1
  refine trace_tv_budget q hq hq' he he' hne ((hTV T).trans ?_)
  have ht' := ht.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (show 0 ≤ log2 (1/ε) by linarith) (hardLength_half hl) hk.le) ha.le)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at ht'
  have hn : 0 ≤ minSingleTV q hq hq' (hardLength ε) := by
    have h1 := hTV 1
    rw [Nat.cast_one,one_mul] at h1
    exact le_trans (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) h1
  refine (mul_le_mul_of_nonneg_right ht' hn).trans ?_
  have hh' := (lt_div_iff₀ hp).mp hh
  simp only [Function.comp_apply] at hh'
  linarith

theorem qualitative_transfer (h : SmallSingleTV q hq hq') (T : ℝ → ℕ)
    (hT : ∀ᶠ ε in 𝓝[>] (0:ℝ), Feasible q hq hq' ε (T ε)) (K : ℝ) (hk : 0 < K) :
    Tendsto (fun ε => (T ε:ℝ) / (log2 (1/ε))^K) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro A
  have ha : 0 < |A|+1 := by positivity
  filter_upwards [hT, log_budget_tendsto.eventually_gt_atTop 0,
    qualitative_exclusion q hq hq' h hk ha] with ε hf hl hh
  apply le_of_lt
  rw [lt_div_iff₀ (by positivity)]
  by_contra! hle
  have hbound := hle.trans (mul_le_mul_of_nonneg_right (show A ≤ |A|+1 by
    linarith [le_abs_self A]) (by positivity))
  exact lt_irrefl _ ((hh (T ε) hbound).1 (T ε) hf)

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``hardLength_tendsto, ``minSingleTV_attained, ``qualitative_exclusion,
      ``qualitative_transfer] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
