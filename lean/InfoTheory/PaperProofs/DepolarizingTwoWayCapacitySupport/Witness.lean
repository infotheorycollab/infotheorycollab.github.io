import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Factor
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Trace
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Finset

def Realizable (n : ℕ) (F : ℂ → ℂ → ℂ) : Prop :=
  ∃ c v : ℕ → ℝ, Paired n c v ∧ (∀ j, 0 ≤ c j) ∧ ∀ x y, sector n c x y = F x y

theorem constant_realizable : Realizable 0 (fun _ _ => 1) := by
  refine ⟨fun _ => 1,fun _ => 1,identity_paired 0,fun j => zero_le_one,?_⟩
  simp [sector]

theorem realize_power {n : ℕ} {F : ℂ → ℂ → ℂ} (h : Realizable n F) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (m : ℕ) :
    Realizable (n+m) (fun x y => F x y * (u*x+v*y)^m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    obtain ⟨c,w,hw,hc,he⟩ := ih
    refine ⟨_,_,linear_paired hw u v,linear_nonneg hc hu hv,fun x y => ?_⟩
    rw [← Nat.add_assoc,linear_sector,he]
    simp only [pow_succ,mul_assoc]

def shape (m s : ℕ) (x y : ℂ) := (2*x)^(2*m)*(2*y)^s*((x+3*y)/2)^m
def value (m s : ℕ) (p : ℝ) := (2*p)^(2*m)*(2*(1-p))^s*((3-2*p)/2)^m

theorem realize_shape (m s : ℕ) : Realizable (3*m+s) (shape m s) := by
  have h1 := realize_power constant_realizable (by norm_num : (0:ℝ) ≤ 2) le_rfl (2*m)
  have h2 := realize_power h1 le_rfl (by norm_num : (0:ℝ) ≤ 2) s
  have h3 := realize_power h2 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 3/2) m
  rw [show 0+2*m+s+m = 3*m+s by omega] at h3
  convert h3 using 1
  funext x y
  unfold shape
  push_cast
  ring

theorem shape_expect {n m s : ℕ} {c : ℕ → ℝ}
    (h : ∀ x y, sector n c x y = shape m s x y) (p : ℝ) :
    expect n c p = value m s p := by
  apply Complex.ofReal_injective
  rw [← sector_real,h]
  unfold shape value
  push_cast
  ring

theorem shape_gf {n m s : ℕ} {c v : ℕ → ℝ} (h : Paired n c v)
    (he : ∀ x y, sector n c x y = shape m s x y) (t : ℂ) :
    ∑ j ∈ range (n+1), (↑(n.choose j) * (v j : ℂ)) * t^j =
      (1+3*t)^(2*m) * (1-t)^s := by
  rw [gf h,he]
  unfold shape
  rw [show 2*((1+3*t)/2) = 1+3*t by ring,show 2*((1-t)/2) = 1-t by ring,
    show ((1+3*t)/2+3*((1-t)/2))/2 = 1 by ring,one_pow,mul_one]

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.constant_realizable, ``PPT.realize_power, ``PPT.realize_shape, ``PPT.shape_expect, ``PPT.shape_gf] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
