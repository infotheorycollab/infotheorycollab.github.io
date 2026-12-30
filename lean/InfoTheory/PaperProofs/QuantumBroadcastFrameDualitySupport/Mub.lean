import InfoTheory.Core.Quantum
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
namespace Mub
open Matrix
open scoped Matrix ComplexConjugate Classical
variable {D : Type} [Fintype D] [Nonempty D]

abbrev Basis (D : Type) := Matrix D D ℂ
abbrev Doubled (D : Type) := Matrix (D × D) D ℂ
abbrev Tensor (D : Type) := Matrix (D × D) (D × D) ℂ

def cols (A : Basis D) : Doubled D :=
  Matrix.of fun x i => conj (A x.1 i) * A x.2 i

def eyeVec (D : Type) : D × D → ℂ := fun x => if x.1=x.2 then 1 else 0

def bell (D : Type) [Fintype D] : Tensor D :=
  (Fintype.card D : ℂ)⁻¹ • vecMulVec (eyeVec D) (eyeVec D)

def plane (A : Basis D) : Tensor D := cols A * (cols A)ᴴ

def residual (A : Basis D) : Tensor D := plane A - bell D

lemma iso (A : Basis D) (h : A * Aᴴ = 1) : cols A *ᵥ (fun _ => 1) = eyeVec D := by
  funext x
  have he := congrArg (fun M : Basis D => M x.2 x.1) h
  simpa [mulVec,dotProduct,Matrix.mul_apply,cols,eyeVec,Matrix.one_apply,
    mul_comm,eq_comm] using he

lemma iso' (A : Basis D) (h : A * Aᴴ = 1) :
    (fun _ => 1) ᵥ* (cols A)ᴴ = eyeVec D := by
  funext x
  have he := congrArg (fun M : Basis D => M x.1 x.2) h
  simpa [vecMul,dotProduct,Matrix.mul_apply,cols,eyeVec,Matrix.one_apply,
    mul_comm,eq_comm] using he

lemma overlap (A B : Basis D) (i j : D) :
    ((cols A)ᴴ * cols B) i j = conj ((Aᴴ * B) i j) * ((Aᴴ * B) i j) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,cols,Matrix.of_apply,
    Fintype.sum_prod_type,map_sum,Finset.sum_mul,Finset.mul_sum,map_mul,
    starRingEnd_apply,star_mul,star_star]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma iso_cols (A : Basis D) (h : Aᴴ * A = 1) : (cols A)ᴴ * cols A = 1 := by
  ext i j
  simp [overlap,h,Matrix.one_apply]

lemma plane_sq (A : Basis D) (h : Aᴴ * A = 1) : plane A * plane A = plane A := by
  unfold plane
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (cols A)ᴴ,iso_cols A h,Matrix.one_mul]

lemma plane_trace (A : Basis D) (h : Aᴴ * A = 1) :
    (plane A).trace = (Fintype.card D : ℂ) := by
  rw [plane,Matrix.trace_mul_comm,iso_cols A h,Matrix.trace_one]

lemma mixed (A B : Basis D) (ha : A*Aᴴ = 1) (hb : B*Bᴴ = 1)
    (hm : ∀ i j, conj ((Aᴴ * B) i j) * ((Aᴴ * B) i j) = (Fintype.card D : ℂ)⁻¹) :
    plane A * plane B = bell D := by
  have he : (cols A)ᴴ * cols B =
      (Fintype.card D : ℂ)⁻¹ • vecMulVec (fun _ => (1:ℂ)) (fun _ => (1:ℂ)) := by
    ext i j
    simp [overlap,hm,vecMulVec]
  unfold plane
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (cols A)ᴴ,he,Matrix.smul_mul,Matrix.mul_smul,
    ← Matrix.mul_assoc,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,iso A ha,iso' B hb]
  rfl

lemma bell_trace (D : Type) [Fintype D] [Nonempty D] : (bell D).trace = 1 := by
  simp [bell,trace,diag,vecMulVec,eyeVec,Fintype.sum_prod_type,
    Fintype.card_ne_zero]

lemma bell_project (A : Basis D) (ha : A*Aᴴ = 1) (ha' : Aᴴ*A = 1) :
    plane A * bell D = bell D ∧ bell D * plane A = bell D := by
  have h : plane A *ᵥ eyeVec D = eyeVec D := by
    rw [← iso A ha,plane,mulVec_mulVec,Matrix.mul_assoc,iso_cols A ha',Matrix.mul_one]
  have h' : eyeVec D ᵥ* plane A = eyeVec D := by
    rw [← iso' A ha,plane,vecMul_vecMul,← Matrix.mul_assoc,iso_cols A ha',Matrix.one_mul]
  constructor
  · rw [bell,Matrix.mul_smul,Matrix.mul_vecMulVec,h]
  rw [bell,Matrix.smul_mul,Matrix.vecMulVec_mul,h']

lemma self_bell (D : Type) [Fintype D] : (bell D)ᴴ = bell D := by
  ext x y
  by_cases hx : x.1=x.2 <;> by_cases hy : y.1=y.2 <;> simp [bell,vecMulVec,eyeVec,hx,hy]

end Mub

open Lean in
run_cmd do
  for n in #[``Mub.iso, ``Mub.overlap, ``Mub.mixed, ``Mub.plane_sq, ``Mub.plane_trace, ``Mub.bell_trace, ``Mub.bell_project] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
