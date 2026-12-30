import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Expected
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.TagEntropy
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Bridge
open scoped Classical
set_option synthInstance.maxSize 1024
namespace Packing
variable {A B D E X Y G H O L R J K I : Type} {m : ℕ}
  [Fintype A] [Fintype B] [Fintype O] [Fintype X] [Fintype Y] [Fintype G] [Fintype H]
  [Fintype L] [Fintype R] [Fintype J] [Fintype K] [Fintype I]
  [DecidableEq L] [DecidableEq R] [DecidableEq J] [DecidableEq K] [DecidableEq I]
  (C : Channel A B X Y G H O D E) (U : Cloud X Y)
  (l : L) (r : R) (w : Candidates I J K)
  (a : Fin m → A) (b : Fin m → B)

open Filter Topology
def fits (η d : ℝ) (m c : ℕ) :=
  c ≤ 1 ∨ (c:ℝ) ≤ 2^((m:ℝ)*(d-η))

def decay (η : ℝ) (m : ℕ) := ((2:ℝ)^(-η))^m

theorem fee_le {η d : ℝ} {c : ℕ} (hc : fits η d m c) :
    fee c d m ≤ decay η m := by
  unfold fee toll decay
  split
  next h =>
    have hp : 0 < (2:ℝ) := by norm_num
    apply le_trans (mul_le_mul_of_nonneg_right (hc.resolve_left (not_le.mpr h))
      (by positivity : 0 ≤ 1 / (2:ℝ)^((m:ℝ)*d)))
    rw [← Real.rpow_mul_natCast hp.le, mul_comm (-η), mul_sub, Real.rpow_sub hp, mul_neg,
      Real.rpow_neg hp.le]
    field_simp <;> try rfl
  next => positivity

variable (t : Tests) (η : ℝ)
def valid := t.left < C.budget₁ U ∧ t.right < C.budget₂ U ∧
  t.x < C.cut U C.first ∧ t.y < C.cut U C.second ∧
  t.both < C.cut U C.tag ∧ t.all < C.joint U

def envelope (m : ℕ) :=
  missed (input U) (leftWeight C U) t.left m + missed (input U) (rightWeight C U) t.right m +
  missCost C U (privateMetric C U C.first) t.x m +
  missCost C U (privateMetric C U C.second) t.y m +
  missCost C U (privateMetric C U C.tag) t.both m +
  missCost C U (fullMetric C U) t.all m + 6 * decay η m

theorem envelope_limit (ht : valid C U t) (hη : 0 < η) :
    Tendsto (envelope C U t η) atTop (𝓝 0) := by
  obtain ⟨hl,hr,hx,hy,hb,ha⟩ := ht
  have hd : Tendsto (decay η) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have h := ((((((left_vanish C U _ hl).add (right_vanish C U _ hr)).add
    (private_limit C U _ hx)).add (private_limit C U _ hy)).add
    (private_limit C U _ hb)).add (full_limit C U ha)).add (hd.const_mul 6)
  simp only [zero_add,mul_zero] at h
  exact h

theorem bound_le {x y j k z : ℕ} (hl : fits η t.left m x) (hr : fits η t.right m y)
    (hx : fits η t.x m j) (hy : fits η t.y m k) (hb : fits η t.both m (j*k))
    (ha : fits η t.all m z) : bound C U t x y j k z m ≤ envelope C U t η m := by
  unfold bound expected envelope
  linarith only [fee_le hl,fee_le hr,fee_le hx,fee_le hy,fee_le hb,fee_le ha]
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.fits, ``Packing.decay, ``Packing.fee_le, ``Packing.valid, ``Packing.envelope, ``Packing.envelope_limit, ``Packing.bound_le] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
