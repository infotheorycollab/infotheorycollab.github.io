module
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Concave cumulative sums and their least majorant. Vectors are padded
by zeros on ℕ, so their two index types can be unrelated. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset

namespace DSH
variable {α β : Type} [Fintype α] [Fintype β] {R : ℕ} {A : ℝ} {u v : ℕ → ℝ}

def sorted (d : α → ℝ) :=
  let f := d ∘ (Fintype.equivFin α).symm
  f ∘ Tuple.sortDesc f

def ranked (d : α → ℝ) (i : ℕ) :=
  if h : i < Fintype.card α then sorted d ⟨i,h⟩ else 0

def rankSum (d : α → ℝ) (k : ℕ) := ∑ i ∈ range k, ranked d i

def slope (u : ℕ → ℝ) (i : ℕ) := u (i+1)-u i

structure Profile (R : ℕ) (A : ℝ) (u : ℕ → ℝ) : Prop where
  start : u 0 = 0
  stop : ∀ i ≥ R, u i = A
  mono : Monotone u
  concave : Antitone (slope u)

theorem sort_sum (d : α → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0)
    {k : ℕ} (hk : Fintype.card α ≤ k) :
    ∑ i ∈ range k, f (ranked d i) = ∑ j, f (d j) := by
  induction k, hk using Nat.le_induction
  · rw [← Fin.sum_univ_eq_sum_range]
    let g := d ∘ (Fintype.equivFin α).symm
    let e := (Tuple.sortDesc g).trans (Fintype.equivFin α).symm
    exact Fintype.sum_equiv e _ _ fun i => by simp [ranked,sorted,e,g]
  · rename_i n hn ih
    rw [sum_range_succ,ih,ranked,dite_eq_right (by omega),hf,add_zero]

theorem prefix_full (d : α → ℝ) (k : ℕ) (hk : Fintype.card α ≤ k) :
    rankSum d k = ∑ i,d i := sort_sum d id rfl hk

theorem ranked_nonneg {d : α → ℝ} (hd : ∀ i, 0 ≤ d i) (k : ℕ) : 0 ≤ ranked d k := by
  unfold ranked
  split
  · exact hd _
  exact le_rfl

theorem prefix_slope (d : α → ℝ) : slope (rankSum d) = ranked d := by
  ext k
  simp [slope,rankSum,sum_range_succ]

theorem prefix_profile {d : α → ℝ} (hd : ∀ i, 0 ≤ d i) :
    Profile (Fintype.card α) (∑ i, d i) (rankSum d) where
  start := by simp [rankSum]
  stop := prefix_full d
  mono := monotone_nat_of_le_succ fun i => by
    rw [← sub_nonneg,← show slope (rankSum d) i = rankSum d (i+1) - rankSum d i from rfl,prefix_slope]
    exact ranked_nonneg hd i
  concave := by
    rw [prefix_slope]
    intro i j hij
    by_cases hj : j < Fintype.card α
    · rw [ranked,ranked,dite_eq_left hj,dite_eq_left (by omega : i < Fintype.card α)]
      exact Tuple.antitone_sortDesc (d ∘ (Fintype.equivFin α).symm) (show (⟨i,by omega⟩ : Fin (Fintype.card α)) ≤ ⟨j,hj⟩ from hij)
    rw [ranked,dite_eq_right hj]
    exact ranked_nonneg hd _

def excess (d : α → ℝ) (t : ℝ) := ∑ i, max (d i-t) 0

theorem prefix_le (d : α → ℝ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    rankSum d k ≤ k*t + excess d t := by
  have hf : max (0-t) 0 = 0 := max_eq_right (by linarith)
  rw [excess, ← sort_sum d (fun y => max (y-t) 0) hf (le_max_right k _)]
  rw [← sub_le_iff_le_add',rankSum,show (k:ℝ)*t = ∑ _i ∈ range k, t by simp,← sum_sub_distrib]
  apply le_trans (sum_le_sum fun i _ => le_max_left _ (0:ℝ))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ _))
    (fun _ _ _ => le_max_right _ _)

theorem prefix_eq {d : α → ℝ} (hd : ∀ i, 0 ≤ d i) (k : ℕ) :
    rankSum d k = k * ranked d k + excess d (ranked d k) := by
  let t := ranked d k
  have h := (prefix_profile hd).concave
  rw [prefix_slope] at h
  have hf : max (0-t) 0 = 0 := max_eq_right (by linarith [ranked_nonneg hd k])
  have he : excess d t = ∑ i ∈ range k, (ranked d i-t) := by
    rw [excess,← sort_sum d (fun y => max (y-t) 0) hf (le_max_right k _)]
    symm
    calc
      _ = ∑ i ∈ range k, max (ranked d i-t) 0 := by
        refine sum_congr rfl fun i hi => (max_eq_left (sub_nonneg.mpr ?_)).symm
        exact h (le_of_lt (mem_range.mp hi))
      _ = _ := by
        refine sum_subset (range_mono (le_max_left _ _)) fun i _ hi =>
          max_eq_right (sub_nonpos.mpr (h (by simpa using hi)))
  change rankSum d k = k*t + excess d t
  rw [he, sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,rankSum]
  ring

theorem prefix_dom {d : α → ℝ} {g : β → ℝ} (hg : ∀ j, 0 ≤ g j)
    (h : ∀ t ≥ 0, excess d t ≤ excess g t) (k : ℕ) : rankSum d k ≤ rankSum g k := by
  rw [prefix_eq hg k]
  exact le_trans (prefix_le d k (ranked_nonneg hg k))
    (add_le_add le_rfl (h _ (ranked_nonneg hg k)))

def cost (R : ℕ) (u : ℕ → ℝ) := ∑ i ∈ range R, slope u i ^ 2

theorem prefix_cost (d : α → ℝ) (hR : Fintype.card α ≤ R) :
    cost R (rankSum d) = ∑ i, d i ^ 2 := by
  rw [cost,prefix_slope]
  exact sort_sum d (· ^ 2) (by norm_num) hR

theorem slope_sum (hu : u 0 = 0) (n : ℕ) :
    ∑ i ∈ range n, slope u i = u n := by
  rw [slope_sum_aux]
  simp [hu]
  where slope_sum_aux : ∑ i ∈ range n, slope u i = u n - u 0 := sum_range_sub u n

theorem major_cost (hu : Profile R A u) (hv : Profile R A v) (hle : v ≤ u) :
    cost R v + ∑ i ∈ range R, (slope u i - slope v i)^2 ≤ cost R u := by
  have ht : 0 ≤ ∑ i ∈ range R, slope v i * (slope u i - slope v i) := by
    simp_rw [← smul_eq_mul,sum_range_by_parts (slope v) (fun i => slope u i - slope v i) R,
      smul_eq_mul, sum_sub_distrib,slope_sum hu.start,slope_sum hv.start,
      hu.stop R le_rfl,hv.stop R le_rfl,sub_self,mul_zero,zero_sub,neg_nonneg]
    exact sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hv.concave (Nat.le_succ _))) (sub_nonneg.mpr (hle _))
  have he : cost R u = (cost R v + ∑ i ∈ range R, (slope u i - slope v i)^2) +
      2 * ∑ i ∈ range R, slope v i * (slope u i - slope v i) := by
    simp only [cost,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith

theorem major_strict (hu : Profile R A u) (hv : Profile R A v) (hle : v ≤ u)
    (hne : ¬ u ≤ v) : cost R v < cost R u := by
  by_contra! h
  have hh := major_cost hu hv hle
  have hs : ∑ i ∈ range R, (slope u i - slope v i)^2 = 0 :=
    le_antisymm (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
  have he := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (slope u i - slope v i))).mp hs
  apply hne
  intro n
  rcases le_total R n with hn|hn
  · rw [hu.stop n hn,hv.stop n hn]
  apply le_of_eq
  rw [← slope_sum hu.start n,← slope_sum hv.start n]
  refine sum_congr rfl fun i hi => sub_eq_zero.mp ?_
  exact eq_zero_of_pow_eq_zero (he i (range_mono hn hi))

theorem widen (hu : Profile R A u) {S : ℕ} (hs : R ≤ S) : Profile S A u :=
  ⟨hu.start,fun _ h => hu.stop _ (hs.trans h),hu.mono,hu.concave⟩

theorem cost_widen (hu : Profile R A u) {S : ℕ} (hs : R ≤ S) : cost R u = cost S u := by
  apply sum_subset (range_mono hs)
  intro i _ hi
  have h : R ≤ i := by simpa using hi
  simp [slope,hu.stop i h,hu.stop (i+1) (by omega)]

end DSH
end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
