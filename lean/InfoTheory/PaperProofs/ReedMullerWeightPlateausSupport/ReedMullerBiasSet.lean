import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PhaseWitness
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.RestrictionDimension
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalSampling
import InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc

/-! Attainable biases and independent bilinear padding for Reed–Muller polynomials. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc (reedMullerCode_mono)
open CssStabilizerGvBarriers ReedMullerGeneralDmc Set

private abbrev Word (m : ℕ) := BitVector m → ZMod 2

/-- Signed biases attained by polynomials of degree at most `d`, in
any finite number of variables. -/
def reedMullerBiasSet (d : ℕ) : Set ℝ :=
  {β | ∃ m : ℕ, ∃ f ∈ reedMullerCode m d, booleanBias f = β}

/-- Relative weights attained by polynomials of degree at most `d`. -/
def reedMullerAttainable (d : ℕ) (x : ℝ) : Prop :=
  ∃ m : ℕ, ∃ f ∈ reedMullerCode m d, (rmWordWeight f:ℝ)/(2:ℝ)^m = x

theorem bias_eq_one_sub_twice_weight {m : ℕ} (f : Word m) :
    booleanBias f = 1 - 2*((rmWordWeight f:ℝ)/(2:ℝ)^m) := by
  rw [booleanBias_eq_one_sub_fraction]
  have hCard : Fintype.card (BitVector m) = 2^m := by simp [BitVector,ZMod.card]
  rw [hCard,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc]
  rfl

theorem reedMullerBiasSet_le_one (d : ℕ) : reedMullerBiasSet d ⊆ Iic 1 := by
  rintro _ ⟨m,f,_,rfl⟩
  rw [mem_Iic,bias_eq_one_sub_twice_weight]
  have h : 0 ≤ 2*((rmWordWeight f:ℝ)/(2:ℝ)^m) := by positivity
  linarith

theorem reedMullerAttainable_iff (d : ℕ) (x : ℝ) :
    reedMullerAttainable d x ↔ 1-2*x ∈ reedMullerBiasSet d := by
  constructor
  · rintro ⟨m,f,hf,hw⟩
    exact ⟨m,f,hf,by rw [bias_eq_one_sub_twice_weight,hw]⟩
  · rintro ⟨m,f,hf,hb⟩
    rw [bias_eq_one_sub_twice_weight] at hb
    exact ⟨m,f,hf,by linarith⟩

private def leftBits (m n : ℕ) : BitVector (m+n) →ₗ[ZMod 2] BitVector m where
  toFun x i := x (Fin.castAdd n i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def rightBits (m n : ℕ) : BitVector (m+n) →ₗ[ZMod 2] BitVector n where
  toFun x i := x (Fin.natAdd m i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- XOR of two polynomials on disjoint coordinate blocks. -/
def xorIndependent {m n : ℕ} (f : Word m) (g : Word n) : Word (m+n) :=
  fun x => f (leftBits m n x) + g (rightBits m n x)

theorem xorIndependent_mem {m n d : ℕ} {f : Word m} {g : Word n}
    (hf : f ∈ reedMullerCode m d) (hg : g ∈ reedMullerCode n d) :
    xorIndependent f g ∈ reedMullerCode (m+n) d :=
  Submodule.add_mem _ (reedMullerCode_comp_linear_dimensions hf (leftBits m n))
    (reedMullerCode_comp_linear_dimensions hg (rightBits m n))

theorem xorIndependent_bias {m n : ℕ} (f : Word m) (g : Word n) :
    booleanBias (xorIndependent f g) = booleanBias f * booleanBias g := by
  let e := Fin.appendEquiv (α := ZMod 2) m n
  have h : (fun p : BitVector m × BitVector n => xorIndependent f g (e p)) =
      fun p => f p.1 + g p.2 := by
    funext p
    change f (fun i => Fin.append p.1 p.2 (Fin.castAdd n i)) +
      g (fun i => Fin.append p.1 p.2 (Fin.natAdd m i)) = f p.1 + g p.2
    simp only [Fin.append_left,Fin.append_right]
  have he : booleanBias (fun p : BitVector m × BitVector n => xorIndependent f g (e p)) =
      booleanBias (xorIndependent f g) := by
    unfold booleanBias
    dsimp only
    rw [e.sum_comp (fun x => signChar (xorIndependent f g x)), Fintype.card_congr e]
  rw [h,booleanBias_product] at he
  exact he.symm

/-- Appending exactly `r` independent bilinear pairs halves the signed
bias once per pair and preserves the degree budget. -/
theorem exists_bilinear_padded_word {m d : ℕ} {f : Word m}
    (hd : 2 ≤ d) (hf : f ∈ reedMullerCode m d) (r : ℕ) :
    ∃ g ∈ reedMullerCode (m+2*r) d, booleanBias g = booleanBias f/(2:ℝ)^r := by
  induction r with
  | zero => simpa using (show ∃ g ∈ reedMullerCode m d, booleanBias g = booleanBias f from ⟨f,hf,rfl⟩)
  | succ r ih =>
      obtain ⟨g,hg,hBias⟩ := ih
      let pair := phaseMonomialWord 2 1
      have hp : pair ∈ reedMullerCode 2 d :=
        reedMullerCode_mono 2 hd (phaseMonomialWord_mem 2 1)
      have hpBias : booleanBias pair = 1/2 := by
        unfold pair
        rw [phaseMonomialWord_bias]
        norm_num
      rw [show m+2*(r+1) = (m+2*r)+2 by omega]
      refine ⟨xorIndependent g pair,xorIndependent_mem hg hp,?_⟩
      rw [xorIndependent_bias,hBias,hpBias,pow_succ]
      ring

open Lean in
run_cmd do
  for name in #[``bias_eq_one_sub_twice_weight, ``reedMullerBiasSet_le_one, ``reedMullerAttainable_iff, ``xorIndependent_mem,
      ``xorIndependent_bias, ``exists_bilinear_padded_word] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
