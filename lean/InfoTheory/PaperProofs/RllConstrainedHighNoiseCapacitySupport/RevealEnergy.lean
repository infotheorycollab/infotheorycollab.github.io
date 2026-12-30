import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RevealTail

/-! Contribution of masks with at least three retained coordinates to
the finite BEC block loss. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {T : ℕ}

def revealCost (P : ProbDist (Words T)) (m : Words T) :=
  Real.log 2 * klDivergence (P.map (retain m)) ProbDist.uniform

def largeCost (P : ProbDist (Words T)) (m : Words T) :=
  if 3 ≤ (keptMask m).card then revealCost P m else 0

lemma reveal_cost_bound (P : ProbDist (Words T)) (m : Words T) :
    largeCost P m ≤ ∑ s : Finset (Fin T), (centeredCoef P s)^2 * largeInclusion s m := by
  by_cases h : 3 ≤ (keptMask m).card
  · rw [largeCost,ite_eq_left h]
    refine (kept_kl_le P m).trans_eq ?_
    simp only [largeInclusion,ite_eq_left h,inclusion,mul_ite,mul_one,mul_zero,
      walshWeight,one_pow,one_mul,← sum_filter]
    have he : (keptMask m).powerset =
        (univ : Finset (Finset (Fin T))).filter (fun s => s ⊆ keptMask m) := by
      ext s
      simp
    rw [he]
  simp [largeCost,largeInclusion,h]

variable (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)

lemma large_cost_sum (P : ProbDist (Words T)) :
    av (revealLaw t ht hu T) (largeCost P) ≤
      ∑ s : Finset (Fin T), (centeredCoef P s)^2 * av (revealLaw t ht hu T) (largeInclusion s) := by
  let f := fun s m => (centeredCoef P s)^2 * largeInclusion s m
  trans av (revealLaw t ht hu T) (fun m => ∑ s, f s m)
  · refine sum_le_sum fun m _ => ?_
    exact mul_le_mul_of_nonneg_left (reveal_cost_bound P m) ((revealLaw t ht hu T).nonneg m)
  rw [av_finset_sum _ _ f]
  simp only [f,av_scale]
  exact le_rfl

lemma large_cost_low (P : ProbDist (Words T)) (k : ℕ) (hk : k ≤ 2) :
    ∑ s : Finset (Fin T) with s.card = k,
      (centeredCoef P s)^2 * av (revealLaw t ht hu T) (largeInclusion s) ≤
      (T:ℝ)*t * ∑ s : Finset (Fin T) with s.card = k, t^s.card * (centeredCoef P s)^2 := by
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  exact (mul_le_mul_of_nonneg_left (large_probability_short t ht hu s
    ((mem_filter.mp hs).2.le.trans hk)) (sq_nonneg _)).trans_eq (by ring)

lemma large_cost_high (n : ℕ) (hT : T*t ≤ 1) :
    ∑ s : Finset (Fin T) with 3 ≤ s.card,
      (centeredCoef (cellLaw n T) s)^2 * av (revealLaw t ht hu T) (largeInclusion s) ≤
      2*(T:ℝ)^2*(n+1)*t^3 + (T:ℝ)^3*t^3/(8*((n:ℝ)+1)^4) := by
  have h := cell_tail n T (le_refl (1:ℝ)) ht (by simpa using hT)
  simp only [one_pow,mul_one,one_mul] at h
  refine le_trans (sum_le_sum ?_) h
  intro s hs
  have hn : s ≠ ∅ := by
    intro he
    simp [he] at hs
  refine (mul_le_mul_of_nonneg_left (large_probability t ht hu s) (sq_nonneg _)).trans_eq ?_
  rw [mul_comm,centeredCoef,ite_eq_right hn]
  rfl

theorem large_cost_cell (n : ℕ) (hT : T*t ≤ 1) :
    av (revealLaw t ht hu T) (largeCost (cellLaw n T)) ≤
      (T:ℝ)*t * ((T:ℝ)*t/(4*((n:ℝ)+1)^2) +
        t^2*((T:ℝ)*(n+1)/3 + (T:ℝ)^2/(4*((n:ℝ)+1)^3))) +
      (2*(T:ℝ)^2*(n+1)*t^3 + (T:ℝ)^3*t^3/(8*((n:ℝ)+1)^4)) := by
  have h1 := large_cost_low t ht hu (cellLaw n T) 1 (by omega)
  rw [cell_single_cost] at h1
  have h2 := (large_cost_low t ht hu (cellLaw n T) 2 le_rfl).trans
    (mul_le_mul_of_nonneg_left (cell_pair_cost n T t) (by positivity))
  have h3 := large_cost_high t ht hu n hT
  rw [mul_add ((T:ℝ)*t)]
  refine (large_cost_sum t ht hu (cellLaw n T)).trans (le_trans ?_ (add_le_add (add_le_add h1 h2) h3))
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : s = ∅
  · simp [hs,centeredCoef]
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
  split_ifs <;> first | omega | simp

end
run_cmd do
  for result in #[``reveal_cost_bound, ``large_cost_sum, ``large_cost_low, ``large_cost_high,
      ``large_cost_cell] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
