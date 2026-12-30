import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassProfile

/-! A finite left-endpoint grid incurs no additive error in its total
distance, and at most one coordinate of slack in each cumulative count. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Real Set MeasureTheory

variable {N : ℕ} {r x : ℝ}

def point (i : Fin N) : ℝ := (i.val:ℝ)/N

lemma point_mem (i : Fin N) : point i ∈ Icc (0:ℝ) 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,(div_le_one hn).mpr (by exact_mod_cast i.isLt.le)⟩

lemma profile_sum (hr : r ∈ Ioo (0:ℝ) 1) (hn : 0 < N) :
    ∑ i : Fin N, profile r (point i) ≤ N * P r := by
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  let a (i : ℕ) := (i:ℝ)/N
  have h₁ (i : ℕ) : 0 ≤ a i := div_nonneg (Nat.cast_nonneg _) hN.le
  have h₂ (i : ℕ) (hi : i < N) : a (i+1) ≤ 1 :=
    (div_le_one hN).mpr (by exact_mod_cast (show i+1 ≤ N from hi))
  have ho (i : ℕ) : a i ≤ a (i+1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hN.le
  have hi (i : ℕ) (h : i < N) : IntervalIntegrable (profile r) volume (a i) (a (i+1)) :=
    ((profile_cont hr).mono (Icc_subset_Icc (h₁ i) (h₂ i h))).intervalIntegrable_of_Icc (ho i)
  have hp (i : ℕ) (h : i < N) :
      profile r (a i)/N ≤ ∫ t in a i..a (i+1), profile r t := by
    refine le_trans ?_ (intervalIntegral.integral_mono_on (ho i)
      (intervalIntegrable_const (c:=profile r (a i))) (hi i h) ?_)
    · rw [intervalIntegral.integral_const,smul_eq_mul]
      unfold a
      push_cast
      exact le_of_eq (by ring)
    · intro t ht
      exact profile_mono hr ⟨h₁ i,(ho i).trans (h₂ i h)⟩
        ⟨(h₁ i).trans ht.1,ht.2.trans (h₂ i h)⟩ ht.1
  have hu := Finset.sum_le_sum (s:=Finset.range N) fun i h => hp i (Finset.mem_range.mp h)
  rw [← Finset.sum_div,intervalIntegral.sum_integral_adjacent_intervals hi,
    show a 0 = 0 by simp [a], show a N = 1 by simp [a,hN.ne'],
    profile_area hr,div_le_iff₀ hN,mul_comm (P r)] at hu
  rw [← Fin.sum_univ_eq_sum_range] at hu
  exact hu

def early (N : ℕ) (t : ℝ) := Finset.univ.filter (fun i : Fin N => point i ≤ t)

lemma early_card {t : ℝ} (ht : 0 ≤ t) :
    ((early N t).card:ℝ) ≤ t*N+1 := by
  have hn : (early N t).card ≤ ⌊t*N⌋₊+1 := by
    rw [← Finset.card_range (⌊t*N⌋₊+1)]
    refine Finset.card_le_card_of_injOn Fin.val ?_ (Fin.val_injective.injOn)
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    have hN : (0:ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor ((div_le_iff₀ hN).mp he)))
  exact (Nat.cast_le.mpr hn).trans (by
    push_cast
    exact add_le_add_left (Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg _))) _)

open Lean in
run_cmd do
  for n in #[``point, ``point_mem, ``profile_sum, ``early, ``early_card] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
