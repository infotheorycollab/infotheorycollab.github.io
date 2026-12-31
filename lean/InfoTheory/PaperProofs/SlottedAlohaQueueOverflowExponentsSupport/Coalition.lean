import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.DegenerateRight

/-! Coalition interior tilts. Finite-event inequalities describe the closed
sublevel set without assigning zero to divergent generating functions.
Compactness provides a common finite set on every bounded box. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Coalition
open Set Real Filter Topology Finset
variable {R Ω : Type*} [Fintype R] {x c : ℝ}

structure Jumps (R Ω : Type*) where
  prob : Ω → ℝ
  nn : ∀ i, 0 ≤ prob i
  total : HasSum prob 1
  tag : Ω → ℤ
  diff : Ω → R → ℤ
  skip : ∀ o j, -1 ≤ diff o j

namespace Jumps
variable (J : Jumps R Ω)

def val (x : ℝ) (v : R → ℝ) (o : Ω) :=
  J.prob o * x^(J.tag o) * ∏ j, max 1 (v j) ^ (J.diff o j)
def part (F : Finset Ω) (x : ℝ) (v : R → ℝ) := ∑ o ∈ F, J.val x v o

def inside (x : ℝ) (v : R → ℝ) :=
  ∀ F : Finset Ω, (∑ o ∈ F, J.prob o*x^(J.tag o)*(∏ j, (v j)^(J.diff o j))) ≤ 1

def domain := {x : ℝ | 0 < x ∧ ∃ v : R → ℝ, (∀ j, 0 < v j) ∧ J.inside x v}

lemma part_cont (F : Finset Ω) (x : ℝ) : Continuous (J.part F x) := by
  unfold part val
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  refine continuous_finsetProd _ fun j _ => ?_
  have h (v : R → ℝ) : 0 < max 1 (v j) := one_pos.trans_le (le_max_left _ _)
  fun_prop (disch := intros; first | left;exact (h _).ne' | exact (h _).ne')

lemma uniform (hx : 1 < x) (hc : 1 ≤ c) (hout : x ∉ J.domain) :
    ∃ (F : Finset Ω) (r : ℝ), 0 < r ∧ r < 1 ∧
    ∀ v ∈ Icc (fun _ : R => (1:ℝ)) (fun _ => c), 1 < J.part F x v * r^(Fintype.card R) := by
  classical
  let B := Icc (fun _ : R => (1:ℝ)) (fun _ => c)
  let U := fun F => {v | 1 < J.part F x v}
  have hx' := one_pos.trans hx
  have hd : Directed (· ⊆ ·) U := by
    have hl {F G : Finset Ω} (h : F ⊆ G) : U F ⊆ U G := by
      intro v hv
      change 1 < ∑ o ∈ F, J.val x v o at hv
      change 1 < ∑ o ∈ G, J.val x v o
      refine lt_of_lt_of_le hv (sum_le_sum_of_subset_of_nonneg h ?_)
      intro i _ _
      refine mul_nonneg (mul_nonneg (J.nn i) (zpow_pos hx' _).le) ?_
      exact prod_nonneg (fun j _ => (zpow_pos (one_pos.trans_le (le_max_left _ _)) _).le)
    exact fun F G => ⟨F ∪ G,hl (subset_union_left),hl (subset_union_right)⟩
  have hu : B ⊆ ⋃ F, U F := by
    intro v hv
    have he (j : R) : max 1 (v j) = v j := max_eq_right (hv.1 j)
    by_contra hh
    apply hout
    refine ⟨hx',v,fun j => one_pos.trans_le (hv.1 j),fun F => ?_⟩
    have h : J.part F x v ≤ 1 := le_of_not_gt (fun ht => hh (mem_iUnion.mpr ⟨F,ht⟩))
    simpa [part,val,he] using h
  obtain ⟨F,hF⟩ := isCompact_Icc.elim_directed_cover U
    (fun F => isOpen_lt continuous_const (J.part_cont F x)) hu hd
  obtain ⟨v,hv,hl⟩ := isCompact_Icc.exists_isMinOn (f:=J.part F x)
    (show B.Nonempty from ⟨fun _ => 1,le_rfl,fun _ => hc⟩) (J.part_cont F x).continuousOn
  have h : 1 < J.part F x v := hF hv
  have ht : ContinuousAt (fun r : ℝ => J.part F x v * r^(Fintype.card R)) 1 := by fun_prop
  have hm := (ht.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).eventually
    (lt_mem_nhds (show 1 < J.part F x v * 1^(Fintype.card R) by simpa))
  obtain ⟨r,hr,hr',hr''⟩ := (hm.and ((eventually_mem_nhdsWithin).and
    ((lt_mem_nhds one_pos : Ioi (0:ℝ) ∈ 𝓝 1).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨F,r,hr'',hr',fun w hw => hr.trans_le (mul_le_mul_of_nonneg_right (hl hw)
    (pow_nonneg (show 0 ≤ r from le_of_lt hr'') _))⟩

end Jumps

open Taper
variable {r d : ℝ} {K : ℕ}

lemma mono (hd : 0 < d) (K : ℕ) (c : ℝ) : Monotone (H K c d) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [step]
  exact le_mul_of_one_le_right (pos _ _ _ _).le (one _ _ _ _)

lemma local_step (hd : 0 < d) (hr : 0 < r) (hr' : r < 1) (he : d*(K+1:ℝ) = 1-r)
    {n m : ℕ} {u : ℤ} (hl : -1 ≤ u) (hu : u ≤ K) (hm : (n:ℤ)+u ≤ m) :
    H K c d n * (ratio K c d (n+K)^u * r) ≤ H K c d m := by
  by_cases h : 0 ≤ u
  · obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [zpow_natCast]
    refine le_trans ?_ ((growth (K:=K) (c:=c) hd (i:=n) (k:=k) (j:=n+K)
      (by omega)).trans (mono hd K c (by omega)))
    rw [← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (pos _ _ _ _).le
      (pow_nonneg (zero_le_one.trans (one _ _ _ _)) _)) hr'.le
  have hu' : u = -1 := by omega
  rw [hu',zpow_neg_one]
  rcases n with _|n
  · refine le_trans ?_ (mono hd K c (Nat.zero_le m))
    exact mul_le_of_le_one_right (pos _ _ _ _).le
      (mul_le_one₀ (inv_le_one_of_one_le₀ (one _ _ _ _)) hr.le hr'.le)
  refine le_trans ?_ (mono hd K c (show n ≤ m by omega))
  rw [step,mul_assoc]
  apply mul_le_of_le_one_right (pos _ _ _ _).le
  rw [mul_left_comm,← div_eq_inv_mul,div_le_iff₀ (zero_lt_one.trans_le (one _ _ _ _))]
  have hg := gap hd K c n
  rw [he] at hg
  nlinarith [one K c d n]

def rivalWeight (K : ℕ) (c d : ℝ) (q : R → ℕ) := ∏ j, H K c d (q j)

lemma rival_pos (K : ℕ) (c d : ℝ) (q : R → ℕ) : 0 < rivalWeight K c d q :=
  prod_pos fun _ _ => pos _ _ _ _

lemma product_step (hd : 0 < d) (hr : 0 < r) (hr' : r < 1) (he : d*(K+1:ℝ) = 1-r)
    {n m : R → ℕ} {u : R → ℤ} (hl : ∀ j, -1 ≤ u j) (hu : ∀ j, u j ≤ K)
    (hm : ∀ j, (n j:ℤ)+u j ≤ m j) :
    rivalWeight K c d n * ((∏ j, ratio K c d (n j+K)^(u j)) * r^(Fintype.card R))
      ≤ rivalWeight K c d m := by
  have hs (j : R) := local_step (c:=c) hd hr hr' he (hl j) (hu j) (hm j)
  have hp := prod_le_prod₀ (s:=Finset.univ)
    (fun j _ => mul_nonneg (pos _ _ _ _).le
      (mul_nonneg (zpow_pos (zero_lt_one.trans_le (one _ _ _ _)) _).le hr.le))
    (fun j _ => hs j)
  simpa only [prod_mul_distrib,prod_const,card_univ,rivalWeight] using hp

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Coalition
end
