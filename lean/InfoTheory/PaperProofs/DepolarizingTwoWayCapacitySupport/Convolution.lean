import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Sectors
import Mathlib.Data.Nat.Choose.Vandermonde
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset
variable {n m k : ℕ} {c d : ℕ → ℝ}

def mix (n m : ℕ) (c d : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ ij ∈ antidiagonal k, ((n.choose ij.1 : ℝ)*(m.choose ij.2 : ℝ))*(c ij.1*d ij.2)) /
    ((n+m).choose k : ℝ)

theorem mix_mul (hk : k ≤ n+m) (c d : ℕ → ℝ) :
    ((n+m).choose k : ℝ)*mix n m c d k =
      ∑ ij ∈ antidiagonal k, ((n.choose ij.1 : ℝ)*(m.choose ij.2 : ℝ))*(c ij.1*d ij.2) := by
  exact mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos hk).ne')

theorem mix_mono {f g : ℕ → ℝ}
    (h : ∀ i ≤ n, ∀ j ≤ m, c i*d j ≤ f i*g j) (k : ℕ) :
    mix n m c d k ≤ mix n m f g k := by
  unfold mix
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum (fun ij _ => ?_)
  by_cases hi : ij.1 ≤ n
  · by_cases hj : ij.2 ≤ m
    · exact mul_le_mul_of_nonneg_left (h _ hi _ hj) (by positivity)
    simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]
  simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]

theorem mix_pos (hc : ∀ i ≤ n, 0 ≤ c i) (hd : ∀ i ≤ m, 0 ≤ d i) (k : ℕ) :
    0 ≤ mix n m c d k := by
  simpa [mix] using (mix_mono (n := n) (m := m) (c := fun _ => 0) (d := fun _ => 0)
    (f := c) (g := d) (fun i hi j hj => by simpa using mul_nonneg (hc i hi) (hd j hj)) k)

theorem mix_constant (hk : k ≤ n+m) (a b : ℝ) :
    mix n m (fun _ => a) (fun _ => b) k = a*b := by
  have hp : (0:ℝ) < (n+m).choose k := by exact_mod_cast Nat.choose_pos hk
  apply mul_left_cancel₀ hp.ne'
  rw [mix_mul hk,Nat.add_choose_eq]
  push_cast
  rw [sum_mul]

theorem mix_norm {a b : ℝ} (hc : ∀ i ≤ n, |c i| ≤ a) (hd : ∀ i ≤ m, |d i| ≤ b)
    (hk : k ≤ n+m) : |mix n m c d k| ≤ a*b := by
  have h := mix_mono (n := n) (m := m) (c := fun i => |c i|) (d := fun j => |d j|)
    (f := fun _ => a) (g := fun _ => b)
    (fun i hi j hj => mul_le_mul (hc i hi) (hd j hj) (abs_nonneg _) ((abs_nonneg _).trans (hc i hi))) k
  rw [mix_constant hk] at h
  apply le_trans _ h
  unfold mix
  rw [abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,Nat.abs_cast]
  exact le_rfl

theorem mix_rectangle (c d : ℕ → ℝ) (hk : k ≤ n+m) :
    ((n+m).choose k : ℝ)*mix n m c d k =
    ∑ i ∈ range (n+1), ∑ j ∈ range (m+1),
      if i+j=k then ((n.choose i : ℝ)*(m.choose j : ℝ))*(c i*d j) else 0 := by
  rw [mix_mul hk,← sum_product']
  let f (ij : ℕ × ℕ) := ((n.choose ij.1 : ℝ)*(m.choose ij.2 : ℝ))*(c ij.1*d ij.2)
  let R := range (n+1) ×ˢ range (m+1)
  change ∑ ij ∈ antidiagonal k, f ij = ∑ ij ∈ R, if ij.1+ij.2=k then f ij else 0
  rw [← sum_filter]
  symm
  refine sum_subset (fun ij hij => mem_antidiagonal.mpr (mem_filter.mp hij).2) ?_
  intro ij hij hno
  have hn : ij ∉ R := fun hr => hno (mem_filter.mpr ⟨hr,mem_antidiagonal.mp hij⟩)
  simp only [R,mem_product,mem_range] at hn
  by_cases hi : ij.1 ≤ n
  · simp [f,Nat.choose_eq_zero_of_lt (by omega : m < ij.2)]
  simp [f,Nat.choose_eq_zero_of_lt (by omega : n < ij.1)]

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.mix_mul, ``PPT.mix_mono, ``PPT.mix_pos, ``PPT.mix_constant, ``PPT.mix_norm, ``PPT.mix_rectangle] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
