import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Convolution
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset
variable {n m : ℕ} {c d v w : ℕ → ℝ}

theorem mix_sector (n m : ℕ) (c d : ℕ → ℝ) (x y : ℂ) :
    sector (n+m) (mix n m c d) x y = sector n c x y * sector m d x y := by
  have he (k : ℕ) (hk : k ∈ range (n+m+1)) :
      (↑((n+m).choose k) * (mix n m c d k : ℂ)) * x^k * y^(n+m-k) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (m+1),
        if i+j=k then (↑(n.choose i)*(c i:ℂ)*x^i*y^(n-i))*
          (↑(m.choose j)*(d j:ℂ)*x^j*y^(m-j)) else 0 := by
    have ht := congrArg Complex.ofReal (mix_rectangle c d (Nat.le_of_lt_succ (mem_range.mp hk)))
    push_cast at ht
    rw [ht]
    simp only [sum_mul]
    refine sum_congr rfl (fun i hi => sum_congr rfl fun j hj => ?_)
    split_ifs with h
    · simp only [mem_range] at hi hj
      rw [← h,show n+m-(i+j) = n-i+(m-j) by omega,pow_add,pow_add]
      push_cast
      ring
    simp
  unfold sector
  rw [sum_congr rfl he,sum_comm]
  simp only [sum_mul]
  refine sum_congr rfl (fun i hi => ?_)
  rw [sum_comm,mul_sum]
  refine sum_congr rfl (fun j hj => ?_)
  have hk : i+j ∈ range (n+m+1) := by simp only [mem_range] at *; omega
  simp [hk]

theorem mix_paired (hc : Paired n c v) (hd : Paired m d w) :
    Paired (n+m) (mix n m c d) (mix n m v w) := by
  intro x y
  rw [mix_sector,mix_sector,hc,hd]

theorem mix_expect (n m : ℕ) (c d : ℕ → ℝ) (x : ℝ) :
    expect (n+m) (mix n m c d) x = expect n c x * expect m d x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,← sector_real,← sector_real,← sector_real,mix_sector]

theorem mix_upper {K : ℝ} (hc : ∀ i ≤ n, c i ≤ K) (hd : ∀ j ≤ m, 0 ≤ d j) (k : ℕ) :
    mix n m c d k ≤ K * mix n m (fun _ => 1) d k := by
  refine (mix_mono (f := fun _ => K) (g := d)
    (fun i hi j hj => mul_le_mul_of_nonneg_right (hc _ hi) (hd _ hj)) k).trans_eq ?_
  unfold mix
  rw [← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.mix_sector, ``PPT.mix_paired, ``PPT.mix_expect, ``PPT.mix_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
