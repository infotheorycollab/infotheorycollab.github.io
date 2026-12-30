import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.PositiveExponent
import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Complement

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel Filter Topology

noncomputable def hardLength (ε : ℝ) : ℕ :=
  ⌊log2 (1/ε) - log2 (log2 (1/ε))⌋₊

theorem hardLength_bounds {ε : ℝ} (he : 0 < ε) (he' : ε < 1/4) :
    1 ≤ hardLength ε ∧ (hardLength ε : ℝ) < log2 (1/ε) ∧
    (hardLength ε : ℝ) * 2 ^ hardLength ε < 1/ε := by
  let L := log2 (1/ε)
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : 2 < L := by
    have h := Real.log_lt_log (by norm_num : (0:ℝ) < 2^2)
      (show (2:ℝ)^2 < 1/ε by rw [lt_div_iff₀ he]; linarith)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    exact (lt_div_iff₀ h2).mpr h
  have hp : 0 < L := by linarith
  have hlg : 0 < log2 L := div_pos (Real.log_pos (by linarith)) h2
  have hh : log2 L ≤ L - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ)<2))
    rw [Real.log_div hp.ne' (by norm_num)] at h
    apply (div_le_iff₀ h2).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hL.le)
      (sub_nonneg.mpr (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]))]
  have h1 : 1 ≤ L - log2 L := by linarith
  have hm : (hardLength ε : ℝ) ≤ L - log2 L := Nat.floor_le (by linarith)
  have hm' : (hardLength ε : ℝ) < L := by linarith
  refine ⟨(Nat.le_floor (by simpa only [Nat.cast_one] using h1)), hm', ?_⟩
  calc
    _ < L * (2:ℝ) ^ (hardLength ε : ℝ) := by
      rw [Real.rpow_natCast]
      exact mul_lt_mul_of_pos_right hm' (by positivity)
    _ ≤ L * (2:ℝ) ^ (L - log2 L) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hm) hp.le
    _ = 1/ε := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), two_rpow_log2 hp, mul_div_cancel₀ _ hp.ne']
      exact two_rpow_log2 (by positivity)

variable (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
include hq hq'

/-- Trace counts feasible in the definition of the minimum trace budget. -/
def Feasible (ε : ℝ) (T : ℕ) : Prop :=
  0 < T ∧ ∃ (A : ℕ → Type) (_ : ∀ n, Fintype (A n)) (_ : ∀ n, Nonempty (A n))
    (e : ∀ n, A n ↪ (Fin n → Bool)) (D : ∀ n, DMC (Fin T → Trace n) (A n)),
      Tendsto (fun n => decoderError (traceDMC q hq hq' T n) (e n) (D n)) atTop (𝓝 0) ∧
      1 - ε ≤ liminf (fun n => log2 (Fintype.card (A n)) / n) atTop

theorem feasible_le_capacity {T : ℕ} {ε : ℝ} (h : Feasible q hq hq' ε T) :
    1 - ε ≤ traceCapacity q hq hq' T := by
  obtain ⟨_,A,i,j,e,D,hE,hR⟩ := h
  exact hR.trans (reconstructible_rate q hq hq' T e D hE)

theorem trace_tv_monotone {m : ℕ} (u v : Fin m → Bool) :
    Monotone (fun T => tvDistance (dmcRow (traceDMC q hq hq' T m) u)
      (dmcRow (traceDMC q hq hq' T m) v)) := by
  apply monotone_nat_of_le_succ
  intro T
  let W := deletionDMC q hq hq' m
  let P (x : Fin m → Bool) (y : Fin T → Trace m) := ∏ i, W.trans x (y i)
  unfold tvDistance
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  conv_rhs =>
    rw [← (Fin.consEquiv (fun _ : Fin (T+1) => Trace m)).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun y _ => ?_
  have h (x : Fin m → Bool) : ∑ a, W.trans x a * P x y = P x y := by
    rw [← Finset.sum_mul, W.sum_one, one_mul]
  change |P u y - P v y| ≤ _
  refine le_trans (le_of_eq ?_) (Finset.abs_sum_le_sum_abs _ _)
  congr 1
  simp only [dmcRow, traceDMC, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Finset.sum_sub_distrib]
  exact (congrArg₂ (· - ·) (h u) (h v)).symm

/-- The hard pair excludes every feasible budget at most T, so the same
strict inequality holds for the minimum of the feasible set. -/
theorem trace_tv_budget {T : ℕ} {ε : ℝ} (he : 0 < ε) (he' : ε < 1/4)
    {u v : Fin (hardLength ε) → Bool} (hne : u ≠ v)
    (htv : tvDistance (dmcRow (traceDMC q hq hq' T (hardLength ε)) u)
      (dmcRow (traceDMC q hq hq' T (hardLength ε)) v) ≤ 1/4) :
    (∀ S, Feasible q hq hq' ε S → T < S) ∧
    (traceDMC q hq hq' T (hardLength ε)).capacity / hardLength ε < 1 - ε := by
  obtain ⟨hm,_,hp⟩ := hardLength_bounds he he'
  have h0 : (0:ℝ) < hardLength ε := Nat.cast_pos.mpr hm
  have hb : ε < 1 / ((hardLength ε:ℝ) * 2 ^ hardLength ε) := by
    rw [lt_div_iff₀ (by positivity), mul_comm]
    exact (lt_div_iff₀ he).mp hp
  constructor
  · intro S hS
    by_contra! h
    have ht := (trace_tv_monotone q hq hq' u v h).trans htv
    obtain ⟨ha,hb'⟩ := trace_tv_threshold q hq hq' S hm hne ht
    linarith [feasible_le_capacity q hq hq' hS]
  · linarith [(trace_tv_threshold q hq hq' T hm hne htv).2]


theorem trace_tv_exponential {T : ℕ} {ε : ℝ} (he : 0 < ε) (he' : ε < 1/4)
    {u v : Fin (hardLength ε) → Bool} (hne : u ≠ v)
    (htv : tvDistance (dmcRow (traceDMC q hq hq' T (hardLength ε)) u)
      (dmcRow (traceDMC q hq hq' T (hardLength ε)) v) ≤ 1/4) :
    ∃ E : ℝ, 0 < E ∧ ∀ n : ℕ, hardLength ε ≤ n → ∀ (M : Type) [Fintype M] [Nonempty M]
      (e : M ↪ (Fin n → Bool)) (D : DMC (Fin T → Trace n) M),
      1 - ε ≤ log2 (Fintype.card M) / n →
      1 - decoderError (traceDMC q hq hq' T n) e D ≤
        (2:ℝ) ^ ((hardLength ε:ℝ) - E * n) :=
  trace_strong_converse q hq hq' T (hardLength_bounds he he').1
    (trace_tv_budget q hq hq' he he' hne htv).2

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``hardLength_bounds, ``feasible_le_capacity, ``trace_tv_monotone, ``trace_tv_budget,
      ``trace_tv_exponential] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
