import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ShiftWeights
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]

def qweight (h : Finset (Fin n) → ℚ) (z : Label n) : ℚ :=
  let g := fun A => h A + (A.card:ℚ)
  match z with
  | .inl A => g A.val
  | .inr (.v i) => g {i}
  | .inr (.e A) => g univ - g A.val.val
  | .inr (.w p) => g p.val.1.val
  | .inr (.prime p) => g univ - g p.val.1.val
  | .inr (.helper p) => g (insert p.val.2 p.val.1.val) - g {p.val.2}

variable (h : Finset (Fin n) → ℚ)
def realRank : Space n := fun A => h A
lemma qweight_real (z : Label n) :
    (qweight h z:ℝ) = weight (realRank h + modular n) z := by
  rcases z with A | (_|_|_|_|_) <;> simp [qweight,weight,cost,realRank,modular]

def scale := ∏ z, (qweight h z).den
def integerWeights (z : Label n) :=
  (∏ i ∈ univ.erase z, (qweight h i).den) * (qweight h z).num.toNat

lemma scale_pos : 0 < scale h := prod_pos fun _ _ => Rat.den_pos _

lemma integer_exact (hp : IsPolymatroid n (realRank h)) (z : Label n) :
    (integerWeights h z:ℝ) = scale h * weight (realRank h + modular n) z := by
  have ha : (0:ℝ) ≤ qweight h z := by
    rw [qweight_real]
    exact zero_le_one.trans (shift_weights hp z)
  have hb : 0 ≤ (qweight h z).num := Rat.num_nonneg.mpr (by exact_mod_cast ha)
  have hc : (0:ℝ) < (qweight h z).den := by exact_mod_cast Rat.den_pos _
  rw [← qweight_real,integerWeights,scale,← prod_erase_mul _ _ (mem_univ z),
    Nat.cast_mul,Nat.cast_mul,mul_assoc,Rat.cast_def,mul_comm (↑(qweight h z).den : ℝ),div_mul_cancel₀ _ hc.ne']
  exact congrArg (fun x : ℝ => (↑(∏ i ∈ univ.erase z, (qweight h i).den) : ℝ) * x)
    (by exact_mod_cast Int.toNat_of_nonneg hb)

lemma integer_pos (hp : IsPolymatroid n (realRank h)) (z : Label n) :
    0 < integerWeights h z := by
  apply (Nat.cast_pos (α:=ℝ)).mp
  rw [integer_exact h hp z]
  exact mul_pos (Nat.cast_pos.mpr (scale_pos h)) (zero_lt_one.trans_le (shift_weights hp z))

end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.qweight_real, ``Gadget.scale_pos, ``Gadget.integer_exact, ``Gadget.integer_pos] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
