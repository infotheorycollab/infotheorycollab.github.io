import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.BlockSource
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Bridge Set
namespace Operational

abbrev Word (X : Type) (n : ℕ) := Fin n → X

def cap (n : ℕ) (r : ℝ) := max 1 ⌊(2:ℝ)^((n:ℝ)*r)⌋₊

theorem cap_bound (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (cap n r : ℝ) ≤ (2:ℝ)^((n:ℝ)*r) := by
  unfold cap
  rw [Nat.cast_max,Nat.cast_one]
  exact max_le (Real.one_le_rpow (by norm_num) (by positivity)) (Nat.floor_le (by positivity))

theorem cap_pos (n : ℕ) (r : ℝ) : 0 < cap n r := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem triple (n : ℕ) {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    cap n (r+a) * cap n a * cap n a ≤ cap n (r+3*a) := by
  apply le_trans _ (le_max_right _ _)
  apply Nat.le_floor
  push_cast
  refine le_trans (mul_le_mul (mul_le_mul (cap_bound n (add_nonneg hr ha)) (cap_bound n ha)
    (by positivity) (by positivity)) (cap_bound n ha) (by positivity) (by positivity)) ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact le_of_eq (congrArg (fun z : ℝ => (2:ℝ)^z) (by ring))

variable {X Z T Y U : Type} [Fintype X] [Fintype Z] [Fintype T]
    (p : ProbDist X) (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ)

def loss (n : ℕ) (f : Word X n → Word Z n → Word Y n) :=
  ∑ x, (iidDist p n).pmf x * ∑ z, (Block.channel n W x).pmf z *
    Block.total n d x (f x z)

def codes (n : ℕ) (m l k : ℕ) (D F : ℝ) :=
  ∃ (f : Word X n → Fin m) (g : Word X n → Fin l) (h : Word X n → Fin k)
    (u : Fin m → Fin l → Word Z n → Word Y n)
    (v : Fin m → Fin k → Word T n → Word U n),
    loss p W d n (fun x => u (f x) (g x)) ≤ n*D ∧
    loss p V e n (fun x => v (f x) (h x)) ≤ n*F

def rates (D F : ℝ) := {R : ℝ | 0 ≤ R ∧ ∀ a : ℝ, 0 < a → ∀ᶠ n in Filter.atTop,
  codes p W V d e n (cap n (R+a)) (cap n a) (cap n a) (D+a) (F+a)}

def common (n m : ℕ) (D F : ℝ) :=
  ∃ (f : Word X n → Fin m) (u : Fin m → Word Z n → Word Y n)
    (v : Fin m → Word T n → Word U n),
    loss p W d n (fun x => u (f x)) ≤ n*D ∧
    loss p V e n (fun x => v (f x)) ≤ n*F

theorem combine {n m l k : ℕ} {D F : ℝ} (hc : codes p W V d e n m l k D F) :
    common p W V d e n (m*l*k) D F := by
  obtain ⟨f,g,h,u,v,hu,hv⟩ := hc
  let j : (Fin m × Fin l) × Fin k ≃ Fin (m*l*k) :=
    (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv
  refine ⟨fun x => j ((f x,g x),h x),fun i => u (j.symm i).1.1 (j.symm i).1.2,
    fun i => v (j.symm i).1.1 (j.symm i).2,?_,?_⟩
  · simpa using hu
  · simpa using hv

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.cap_bound, ``Operational.cap_pos, ``Operational.triple, ``Operational.combine] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
