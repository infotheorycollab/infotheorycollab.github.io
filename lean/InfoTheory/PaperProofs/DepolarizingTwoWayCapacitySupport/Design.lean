import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Packet
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Discretize
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open Finset MeasureTheory PPT

/-- Finite-factor design. K is both the mesh denominator and a lower
bound for the number of identity-noise factors per positive factor. -/
structure Design (C ε : ℝ) where
  n : ℕ
  hn : 0 < n
  coeff : ℕ → ℝ
  pos : ∀ i, 0 ≤ coeff i
  cost : ∑ i ∈ range (n+1), coeff i * expense (node n i) ≤ C*log 2
  cap : ∀ w : ℂ, ‖w‖ ≤ 1 → penalty n w +
    (∑ i ∈ range (n+1), coeff i * logMag n (node n i) w) ≤ ε

theorem design_exists {a b ε : ℝ} (h : Params a b) (he : rootEq a = log 3)
    (hβ : beta a b < b) (hε : 0 < ε) : Nonempty (Design (objective a b) ε) := by
  haveI : IsFiniteMeasure (nu a b) := (primal_combo h hβ).finite a
  obtain ⟨n,hn,hm⟩ := uniformly_bounded h he hβ hε
  refine ⟨⟨n,hn,weight (nu a b) n,fun _ => ENNReal.toReal_nonneg,discrete_cost h he hβ hn,?_⟩⟩
  intro w hw
  have hg := (quadrature (support_nu h hβ) n (fun c => logMag n c w)).2
  rw [← hg]
  exact hm w hw

namespace Design
variable {C ε : ℝ} (d : Design C ε)

def count (m i : ℕ) := ⌈d.coeff i*m⌉₊
def total (m : ℕ) := ∑ i ∈ range (d.n+1), d.count m i
def poly (m r : ℕ) (x : ℝ) :=
  factor 4 x ^ m * factor 0 x ^ r *
  ∏ i ∈ range (d.n+1), factor (node d.n i) x ^ d.count m i
def valueCap (m r : ℕ) (z : ℂ) :=
  m * logMag d.n 4 z + r * logMag d.n 0 z +
  ∑ i ∈ range (d.n+1), d.count m i * logMag d.n (node d.n i) z

theorem packet (m r : ℕ) :
    Packet (m+r+d.total m) (d.poly m r) (d.valueCap m r) := by
  have h₁ := (Packet.single (c := 4) (by constructor <;> norm_num) d.n).power m
  have h₂ := (Packet.single (c := 0) (by constructor <;> norm_num) d.n).power r
  rw [Nat.mul_one] at h₁ h₂
  refine (h₁.times h₂).times (Packet.family _ _ _ _ ?_)
  intro i hi
  have hn := node_mem d.hn (mem_range_succ_iff.mp hi)
  have h := (Packet.single (show node d.n i ∈ Set.Icc (0:ℝ) 4 from
    ⟨zero_le_one.trans hn.1,by linarith [hn.2]⟩) d.n).power (d.count m i)
  rwa [Nat.mul_one] at h

theorem block {m r : ℕ} (hr : m*d.n ≤ r) :
    Block (m+r+d.total m) (exp (m*ε)*(↑(m+r+d.total m : ℕ)+1)) (d.poly m r) := by
  apply (d.packet m r).capped
  intro w hw
  apply le_trans _ (mul_le_mul_of_nonneg_left (d.cap w hw) (Nat.cast_nonneg m))
  unfold valueCap penalty
  rw [mul_add,mul_add,mul_sum]
  apply add_le_add
  · change (m:ℝ)*logMag d.n 4 w + r*logMag d.n 0 w ≤
      m*logMag d.n 4 w + (m:ℝ)*(d.n*logMag d.n 0 w)
    rw [← mul_assoc (m:ℝ) (d.n:ℝ)]
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_right (by exact_mod_cast hr)
      (cut_nonpos (mesh_pos _) (mesh_le _) (mag_le hw (by constructor <;> norm_num))))
  apply sum_le_sum
  intro i hi
  have hn := node_mem d.hn (mem_range_succ_iff.mp hi)
  rw [← mul_assoc,mul_comm (m:ℝ)]
  exact mul_le_mul_of_nonpos_right (Nat.le_ceil _)
    (cut_nonpos (mesh_pos _) (mesh_le _) (mag_le hw ⟨zero_le_one.trans hn.1,hn.2⟩))

end Design
end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.design_exists, ``Carleman.Design.packet, ``Carleman.Design.block] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
