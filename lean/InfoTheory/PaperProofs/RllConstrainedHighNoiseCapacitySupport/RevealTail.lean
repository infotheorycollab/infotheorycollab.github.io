import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BscWeights

/-! Inclusion probabilities for the BEC mask. If a singleton or pair
is included in a mask of size at least three, an additional position
outside it must also have been revealed. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {T : ℕ} (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)

def revealLaw (T : ℕ) := iidDist (ProbDist.bernoulli t ht hu) T

def inclusion (s : Finset (Fin T)) (m : Words T) : ℝ :=
  if s ⊆ keptMask m then 1 else 0

def largeInclusion (s : Finset (Fin T)) (m : Words T) : ℝ :=
  if 3 ≤ (keptMask m).card then inclusion s m else 0

lemma reveal_probability (s : Finset (Fin T)) :
    av (revealLaw t ht hu T) (inclusion s) = t^s.card := by
  let P := ProbDist.bernoulli t ht hu
  let F (i : Fin T) (b : Bool) := P.pmf b * (if i ∈ s → b = true then 1 else 0)
  have he (m : Words T) :
      inclusion s m = ∏ i, if i ∈ s → m i = true then (1:ℝ) else 0 := by
    by_cases h : s ⊆ keptMask m
    · rw [inclusion,ite_eq_left h]
      symm
      exact prod_eq_one (fun i _ => ite_eq_left (fun hi => (mem_filter.mp (h hi)).2))
    rw [inclusion,ite_eq_right h]
    obtain ⟨i,hi,hn⟩ := not_subset.mp h
    have hm : m i ≠ true := fun hm => hn (mem_filter.mpr ⟨mem_univ _,hm⟩)
    exact (prod_eq_zero (mem_univ i) (ite_eq_right (fun e => hm (e hi)))).symm
  calc
    _ = ∑ m : Words T, ∏ i, F i (m i) := by
      refine sum_congr rfl fun m _ => ?_
      simp only [F,prod_mul_distrib,he]
      rfl
    _ = ∏ i, ∑ b, F i b := (Fintype.prod_sum F).symm
    _ = ∏ i, if i ∈ s then t else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases h : i ∈ s
      · simp [F,h,P,ProbDist.bernoulli]
      simpa [F,h] using P.sum_one
    _ = _ := by simp

lemma av_finset_sum {A I : Type} [Fintype A] (P : ProbDist A) (s : Finset I)
    (f : I → A → ℝ) :
    av P (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, av P (f i) := by
  simp only [av,mul_sum]
  rw [sum_comm]

lemma large_probability (s : Finset (Fin T)) :
    av (revealLaw t ht hu T) (largeInclusion s) ≤ t^s.card := by
  rw [← reveal_probability t ht hu s]
  refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ ((revealLaw t ht hu T).nonneg m)
  unfold largeInclusion inclusion
  split_ifs <;> norm_num

lemma large_probability_short (s : Finset (Fin T)) (hs : s.card ≤ 2) :
    av (revealLaw t ht hu T) (largeInclusion s) ≤ (T:ℝ)*t*t^s.card := by
  let B := (univ : Finset (Fin T)) \ s
  calc
    _ ≤ av (revealLaw t ht hu T) (fun m => ∑ i ∈ B, inclusion (insert i s) m) := by
      refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ ((revealLaw t ht hu T).nonneg m)
      have hp (i : Fin T) (_ : i ∈ B) : 0 ≤ inclusion (insert i s) m := by
        unfold inclusion
        split <;> norm_num
      by_cases hm : 3 ≤ (keptMask m).card
      · have hn : ¬keptMask m ⊆ s := by
          intro h
          have := card_le_card h
          omega
        obtain ⟨i,hi,hn'⟩ := not_subset.mp hn
        have hb : i ∈ B := mem_sdiff.mpr ⟨mem_univ _,hn'⟩
        have he : largeInclusion s m = inclusion (insert i s) m := by
          simp [largeInclusion,inclusion,hm,insert_subset_iff,hi]
        rw [he]
        exact single_le_sum hp hb
      rw [largeInclusion,ite_eq_right hm]
      exact sum_nonneg hp
    _ = (B.card:ℝ)*t^(s.card+1) := by
      rw [av_finset_sum _ B (fun i => inclusion (insert i s))]
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun i hi => ?_
      rw [reveal_probability,card_insert_of_notMem (mem_sdiff.mp hi).2]
    _ ≤ (T:ℝ)*t^(s.card+1) := by
      have h : B.card ≤ T := by simpa using card_le_univ B
      gcongr
    _ = _ := by rw [pow_succ]; ring

end
run_cmd do
  for result in #[``reveal_probability, ``av_finset_sum, ``large_probability,
      ``large_probability_short] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
