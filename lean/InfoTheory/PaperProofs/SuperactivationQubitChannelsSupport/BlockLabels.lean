import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockKernel
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockRational
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ}

abbrev Slot (d : ℕ) := Option (Option (Fin d))

def level (a : Fin d → ℝ) : Slot d → ℝ
  | some (some k) => a k
  | _ => 1

def T (a : Fin d → ℝ) : Op (Slot d) := diagonal (fun i => (level a i:ℂ))

def S (c : Fin d → ℝ) : Op (Slot d) := Matrix.of fun i j =>
  match i,j with
  | none, some (some k) | some (some k), none => (c k:ℂ)
  | _,_ => 0

def H (d : ℕ) : Op (Slot d) := Matrix.of fun i j =>
  match i,j with
  | some none, some (some _) | some (some _), some none => 1
  | _,_ => 0

def Y (a : Fin d → ℝ) (s : ℝ) : Op (Slot d) := Matrix.of fun i j =>
  match i,j with
  | some (some k), some none => ((((1-s)*a k+s)⁻¹:ℝ):ℂ)
  | some none, some (some k) => ((((1-s)+s*a k)⁻¹:ℝ):ℂ)
  | _,_ => 0

def edge (d : ℕ) (u v : ℝ) : Op (Slot d) := Matrix.of fun i j =>
  match i,j with
  | none, some none => (u:ℂ)
  | some none, none => (v:ℂ)
  | _,_ => 0

theorem size : Fintype.card (Slot d) = d+2 := by simp [Slot]

theorem S_herm (c : Fin d → ℝ) : (S c).IsHermitian := by
  ext i j; rcases i with _|(_|i) <;> rcases j with _|(_|j) <;> simp [S]

theorem H_herm (d : ℕ) : (H d).IsHermitian := by
  ext i j; rcases i with _|(_|i) <;> rcases j with _|(_|j) <;> simp [H]

theorem S_trace (c : Fin d → ℝ) : (S c).trace = 0 := by
  simp [Matrix.trace,Fintype.sum_option,S]

theorem H_trace (d : ℕ) : (H d).trace = 0 := by
  simp [Matrix.trace,Fintype.sum_option,H]

theorem T_pos {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) : (T a).PosDef := by
  apply PosDef.diagonal
  intro i
  apply Complex.zero_lt_real.mpr
  rcases i with _|(_|k)
  · exact zero_lt_one
  · exact zero_lt_one
  · exact ha k

end Block
open Lean in
run_cmd do
  for n in #[``Block.size, ``Block.S_herm, ``Block.H_herm, ``Block.S_trace, ``Block.H_trace, ``Block.T_pos] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
