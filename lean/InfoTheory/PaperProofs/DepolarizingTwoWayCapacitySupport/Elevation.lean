import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Padding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology Finset

/-- Signed falling powers and the exact remainder after their value at h=0. -/
def fall (x h : ℝ) : ℕ → ℝ
  | 0 => 1
  | r+1 => fall x h r * (x-r*h)

def loss (x h : ℝ) : ℕ → ℝ
  | 0 => 0
  | r+1 => x*loss x h r - r*fall x h r

theorem fall_loss (x h : ℝ) (r : ℕ) : fall x h r = x^r + h*loss x h r := by
  induction r with
  | zero => simp [fall,loss]
  | succ r ih =>
    rw [fall,loss,pow_succ,ih]
    ring

theorem loss_zero (x : ℝ) (r : ℕ) :
    loss x 0 (r+1) = -((r:ℝ)*(r+1)/2)*x^r := by
  induction r with
  | zero => simp [loss]
  | succ r ih =>
    rw [loss,ih,fall_loss,pow_succ]
    push_cast
    ring

theorem fall_cont (r : ℕ) :
    Continuous (fun z : ℝ × ℝ => fall z.2 z.1 r) := by
  induction r with
  | zero => simp only [fall]; exact continuous_const
  | succ r ih =>
    simp only [fall]
    exact ih.mul (continuous_snd.sub (continuous_const.mul continuous_fst))

theorem loss_cont (r : ℕ) :
    Continuous (fun z : ℝ × ℝ => loss z.2 z.1 r) := by
  induction r with
  | zero => simp only [loss]; exact continuous_const
  | succ r ih =>
    simp only [loss]
    exact (continuous_snd.mul ih).sub (continuous_const.mul (fall_cont r))

/-- The sharp first-order bound only needs to be checked at the peak. -/
theorem uniform_elevation {F : ℝ → ℝ} {J : ℝ × ℝ → ℝ} {q a : ℝ}
    (hc : Continuous F) (hj : ∀ x : ℝ, ContinuousAt J (0,x))
    (hm : ∀ x ∈ Set.Icc (0:ℝ) 1, F x ≤ 1)
    (hu : ∀ x ∈ Set.Icc (0:ℝ) 1, x ≠ q → F x < 1) (ha : J (0,q) < a) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ h →
      F x+h*J (h,x) ≤ 1+h*a := by
  let P := fun h x => x ∈ Set.Icc (0:ℝ) 1 → 0 ≤ h → F x+h*J (h,x) ≤ 1+h*a
  suffices ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (0,x), P z.1 z.2 by
    exact (isCompact_Icc.eventually_forall_of_forall_eventually (P := P) this).mono
      fun _ h x hx => h x hx hx
  unfold P
  intro x hx
  by_cases he : x = q
  · subst x
    filter_upwards [(hj q).eventually (Iio_mem_nhds ha)] with z hz
    intro hw hp
    exact add_le_add (hm _ hw) (mul_le_mul_of_nonneg_left (le_of_lt hz) hp)
  have h1 : ContinuousAt (fun z : ℝ × ℝ => F z.2 + z.1*J z) (0,x) :=
    (hc.comp continuous_snd).continuousAt.add (continuousAt_fst.mul (hj x))
  have h2 : ContinuousAt (fun z : ℝ × ℝ => 1+z.1*a) (0,x) := by fun_prop
  filter_upwards [h1.eventually_lt h2 (by simpa using hu x hx he)] with z hz
  exact fun _ _ => hz.le

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.fall_loss, ``PPT.loss_zero, ``PPT.fall_cont, ``PPT.loss_cont, ``PPT.uniform_elevation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
