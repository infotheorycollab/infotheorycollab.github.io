import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonMonotone
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.JohnsonReturn

/-! Diagonal cost of two stopping times, charged to the unrestricted return probability. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
noncomputable section
open Finset
namespace Chain
variable {P : ℕ → ℕ → ℝ} {d : ℕ → ℝ} {m k i : ℕ} (C : Chain P d m)
include C

theorem positive (t : ℕ) (hi : i < m) : 0 ≤ killed P m t i := by
  induction t generalizing i with
  | zero => rw [killed]; split <;> norm_num
  | succ t ih =>
    rw [killed]
    exact Finset.sum_nonneg fun j hj => mul_nonneg (ih (mem_range.mp hj))
      (C.prob j (mem_range.mp hj) i hi)

theorem dominated (hk : k < m) (t : ℕ) (hi : i ≤ k) :
    killed P k t i ≤ killed P m t i := by
  induction t generalizing i with
  | zero => simp only [killed,le_refl]
  | succ t ih =>
    rw [killed,killed]
    refine le_trans (b:=∑ j ∈ range k, killed P m t j*P j i) ?_ ?_
    · exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (ih (mem_range.mp hj).le)
        (C.prob j ((mem_range.mp hj).trans hk) i (by omega))
    exact sum_le_sum_of_subset_of_nonneg (range_mono hk.le) fun j hj _ =>
      mul_nonneg (C.positive t (mem_range.mp hj)) (C.prob j (mem_range.mp hj) i (by omega))

theorem trunc_positive (hk : k < m) (t : ℕ) (hi : i ≤ k) : 0 ≤ killed P k t i :=
  killed_nonneg (fun j hj l hl => C.prob j (by omega) l (by omega)) t hi

theorem trunc_charge (hk : k < m) (s t : ℕ) :
    killed P k s k*stay P k t (fun _ => 1) ≤ d k*killed P m (s+t) 0 := by
  rw [← return_split C.pos C.unit C.rev,stay,Finset.mul_sum,Finset.mul_sum]
  refine le_trans (b:=∑ j ∈ range k, d k*(killed P m s j*killed P m t j/d j)) ?_ ?_
  · refine sum_le_sum fun j hj => ?_
    have hjk := mem_range.mp hj
    have hjm := hjk.trans hk
    have h₀ := (div_le_iff₀ (C.mult k hk)).mp (C.density_decreasing s j hjm k hk hjk.le)
    rw [mul_one]
    apply le_trans (mul_le_mul ((C.dominated hk s le_rfl).trans h₀) (C.dominated hk t hjk.le)
      (C.trunc_positive hk t hjk.le) ((C.positive s hk).trans h₀))
    exact le_of_eq (by ring)
  refine sum_le_sum_of_subset_of_nonneg (range_mono hk.le) fun j hj _ => ?_
  have hjm := mem_range.mp hj
  exact mul_nonneg (C.mult k hk).le (div_nonneg
    (mul_nonneg (C.positive s hjm) (C.positive t hjm)) (C.mult j hjm).le)

theorem diagonal_charge (hk : k < m) (t : ℕ) :
    minorant P k t (fun _ => 1) ≤
    ((∑ i ∈ range k, d i)+t*d k)*killed P m t 0 := by
  have he (i) (hi : i ∈ range k) : killed P k t i*1 ≤ d i*killed P m t 0 := by
    have hi' := mem_range.mp hi
    have h := C.density_decreasing t 0 C.pos i (hi'.trans hk) (Nat.zero_le i)
    rw [C.unit,div_one,div_le_iff₀ (C.mult i (hi'.trans hk)),mul_comm] at h
    rw [mul_one]
    exact (C.dominated hk t hi'.le).trans h
  have ht (s) (hs : s ∈ range t) : exitMass P k s * stay P k (t-1-s) (fun _ => 1) ≤
      d k*killed P m t 0 := by
    have h := C.trunc_charge hk (s+1) (t-1-s)
    have := mem_range.mp hs
    rwa [show s+1+(t-1-s)=t by omega] at h
  rw [minorant,one_mul,add_mul,stay,Finset.sum_mul,mul_assoc]
  exact add_le_add (sum_le_sum he) (by
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum ht)

end Chain
end
open Lean Elab Command Chain in
run_cmd do
  for result in #[``positive,``dominated,``trunc_positive,``trunc_charge,``diagonal_charge] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent.Johnson
