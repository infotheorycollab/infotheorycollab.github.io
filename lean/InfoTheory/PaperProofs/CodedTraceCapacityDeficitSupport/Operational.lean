import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Genie

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel Filter Topology

variable {X Y M : Type*} [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]

/-- Average error under a uniform message law and an arbitrary stochastic decoder. -/
noncomputable def decoderError (W : DMC X Y) (e : M → X) (D : DMC Y M) :=
  1 - ∑ y, ∑ i, ((dmcPrecomp W e).joint ProbDist.uniform).pmf (i,y) * D.trans y i

theorem randomized_fano (W : DMC X Y) (e : M → X) (D : DMC Y M) :
    log2 (Fintype.card M) ≤ W.capacity + 1 + decoderError W e D * log2 (Fintype.card M) := by
  classical
  let J := (dmcPrecomp W e).joint ProbDist.uniform
  have hex (y : Y) : ∃ j, ∀ i, J.pmf (i,y) ≤ J.pmf (j,y) := by
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => J.pmf (i,y))
      Finset.univ_nonempty
    exact ⟨j, fun i => hj i (Finset.mem_univ _)⟩
  choose g hg using hex
  have he : estErrorProb J g ≤ decoderError W e D := by
    have hs : (∑ y, ∑ i, J.pmf (i,y) * D.trans y i) ≤ 1 - estErrorProb J g := by
      rw [one_sub_estErrorProb]
      apply Finset.sum_le_sum
      intro y _
      calc
        _ ≤ ∑ i, J.pmf (g y,y) * D.trans y i := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hg y i) (D.nonneg y i)
        _ = _ := by rw [← Finset.mul_sum, D.sum_one, mul_one]
    exact le_sub_comm.mpr hs
  have hcap : mutualInfo J ≤ W.capacity := by
    unfold J
    rw [dmcPrecomp_mutualInfo_eq]
    exact Known.mutualInfo_le_capacity _ _
  have hH : shannonEntropy J.fst = log2 (Fintype.card M) := by
    unfold J
    rw [dmc_joint_fst, Known.shannonEntropy_uniform]
  have hID : log2 (Fintype.card M) = condEntropy J + mutualInfo J := by
    unfold condEntropy mutualInfo
    linarith
  have hlog : 0 ≤ log2 (Fintype.card M) := by
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := M)))
      (Real.log_nonneg (by norm_num))
  linarith [fano_inequality_card J g,
    Known.binaryEntropy_le_one (estErrorProb_nonneg J g) (estErrorProb_le_one J g),
    mul_le_mul_of_nonneg_right he hlog]

variable (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (T : ℕ)
include hq hq'

theorem trace_fano {n : ℕ} (e : M ↪ (Fin n → Bool)) (D : DMC (Fin T → Trace n) M) :
    log2 (Fintype.card M) ≤ (traceDMC q hq hq' T n).capacity + 1 +
      decoderError (traceDMC q hq hq' T n) e D * n := by
  let W := traceDMC q hq hq' T n
  have hlog : log2 (Fintype.card M) ≤ n := by
    have hc : Fintype.card M ≤ 2 ^ n := by simpa using Fintype.card_le_of_injective e e.injective
    have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
    apply (div_le_iff₀ h).mpr
    rw [← Real.log_pow]
    exact Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast hc)
  have hE : 0 ≤ decoderError W e D := by
    unfold decoderError
    apply sub_nonneg.mpr
    let J := (dmcPrecomp W e).joint ProbDist.uniform
    rw [← J.sum_one, Fintype.sum_prod_type_right]
    refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun i _ => ?_
    apply mul_le_of_le_one_right (J.nonneg _)
    exact (Finset.single_le_sum (fun j _ => D.nonneg y j) (Finset.mem_univ i)).trans_eq (D.sum_one y)
  exact (randomized_fano W e D).trans (add_le_add_right (mul_le_mul_of_nonneg_left hlog hE) _)

theorem genie_finite {m n : ℕ} (hm : 0 < m) (hn : m ≤ n)
    (e : M ↪ (Fin n → Bool)) (D : DMC (Fin T → Trace n) M) :
    log2 (Fintype.card M) / n ≤ (traceDMC q hq hq' T m).capacity / m + (m:ℝ)/n +
      decoderError (traceDMC q hq hq' T n) e D := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (hm.trans_le hn)
  rw [div_le_iff₀ hp, add_mul, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith [trace_fano q hq hq' T e D, traceDMC_block_bound q hq hq' T n hm]

/-- Any sequence of nonempty codes with vanishing average error has liminf
rate at most the trace information capacity. -/
theorem reconstructible_rate {A : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    (e : ∀ n, A n ↪ (Fin n → Bool)) (D : ∀ n, DMC (Fin T → Trace n) (A n))
    (hE : Tendsto (fun n => decoderError (traceDMC q hq hq' T n) (e n) (D n))
      atTop (𝓝 0)) :
    liminf (fun n => log2 (Fintype.card (A n)) / n) atTop ≤ traceCapacity q hq hq' T := by
  by_contra! h
  obtain ⟨a, ha, ha'⟩ := exists_between h
  obtain ⟨b, hb, hb'⟩ := exists_between ha'
  have hc := eventually_lt_of_limsup_lt ha (by
    refine ⟨1, eventually_map.mpr ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (traceDMC_le_length q hq hq' T n))
  have hr := eventually_lt_of_lt_liminf hb' (by
    refine ⟨0, eventually_map.mpr (Eventually.of_forall fun n => ?_)⟩
    exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A n)))
      (Real.log_nonneg (by norm_num))) (Nat.cast_nonneg _))
  have hsmall := (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
    tendsto_natCast_atTop_atTop).add hE
  rw [zero_add] at hsmall
  obtain ⟨n, hn, h₁, h₂, h₃⟩ := ((eventually_gt_atTop 0).and (hc.and (hr.and
    (hsmall.eventually (gt_mem_nhds (sub_pos.mpr hb)))))).exists
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_lt_iff₀ hp] at h₁
  rw [lt_div_iff₀ hp] at h₂
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ hp] at h₃
  linarith [trace_fano q hq hq' T (e n) (D n)]

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``randomized_fano, ``trace_fano, ``genie_finite, ``reconstructible_rate] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
