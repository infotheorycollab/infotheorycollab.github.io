import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedShells
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedEnvelope

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {m a : ℕ}

lemma binary_card (m : ℕ) : Fintype.card (BitVector m) = 2^m := by
  simp [BitVector,ZMod.card]

lemma full_moment (m : ℕ) {z : ℝ} (hz : 0 < z) :
    ∑ x : BitVector m, z^bitWeight x = (1+z)^m := by
  simpa [bitWeight_zero,signChar_zero] using transform (0 : BitVector m) hz

/-- A single kernel works at every tilt. Restricting it to exact dimension
a only decreases its unnormalized weight enumerator. -/
lemma good_spectrum (ha : a ≤ m) :
    ∃ A : BitSubspace m, rank A = a ∧ ∀ z : ℝ, 0 < z →
      binWeightEnum A z ≤ 1 + (m+1:ℝ)*(1+z)^m / 2^(m-a) := by
  let w (x : BitVector m) : Fin (m+1) := ⟨bitWeight x,Nat.lt_succ_of_le (bitWeight_le x)⟩
  let maps : Fintype (BitVector m →ₗ[ZMod 2] BitVector (m-a)) :=
    Fintype.ofInjective (fun L : BitVector m →ₗ[ZMod 2] BitVector (m-a) => ⇑L)
      (fun _ _ h => LinearMap.ext (congrFun h))
  obtain ⟨L,hL⟩ := kernel_fibers (F:=ZMod 2) (W:=BitVector (m-a)) w
  obtain ⟨A,hA,hr⟩ := kernel_subspace ha L
  refine ⟨A,hr,fun z hz => ?_⟩
  have he := hL (fun j => z^j.val) (fun j => pow_nonneg hz.le _)
  dsimp only [w] at he
  rw [binary_card,full_moment m hz,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
    Nat.cast_pow,Nat.cast_ofNat,mul_comm _ ((m:ℝ)+1)] at he
  exact (kernel_bound L A hA (fun x => z^bitWeight x) (fun x => pow_nonneg hz.le _)).trans
    (by rw [bitWeight_zero,pow_zero]; exact add_le_add_right ((le_div_iff₀ (by positivity)).mpr he) _)

lemma good_partition (ha : a ≤ m) :
    ∃ A : BitSubspace m, rank A = a ∧ ∀ θ : ℝ,
      partition A θ ≤ (m+2:ℝ) * max ((2^a:ℝ)⁻¹) (((1+tilt θ)/2)^m) := by
  obtain ⟨A,hr,hg⟩ := good_spectrum ha
  refine ⟨A,hr,fun θ => ?_⟩
  have hpow : (2:ℝ)^(m-a)*2^a = 2^m := by rw [← pow_add,Nat.sub_add_cancel ha]
  rw [partition,card_space,hr]
  refine (div_le_div_of_nonneg_right (hg _ (tilt_pos θ)) (by positivity)).trans ?_
  have eq : ((m+1:ℝ)*(1+tilt θ)^m / 2^(m-a)) / 2^a = (m+1:ℝ)*(((1+tilt θ)/2)^m) := by
    rw [div_pow,← hpow]
    ring
  rw [add_div,one_div,eq]
  let x := ((2^a:ℝ)⁻¹)
  let y := ((1+tilt θ)/2)^m
  have h₁ := le_max_left x y
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right x y) (show 0 ≤ (m+1:ℝ) by positivity)
  change x+(m+1:ℝ)*y ≤ ((m:ℝ)+2)*max x y
  linarith

open Lean in
run_cmd do
  for n in #[``binary_card, ``full_moment, ``good_spectrum, ``good_partition] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
