import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.TemplateShift
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.MonomialBasis

/-! Counting the compressed encodings for a fixed template and digit metadata. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc ReedMullerGeneralDmc
open CssStabilizerGvBarriers Finset

/-- Once the cheaper digits and carries are specified, only the projected
polynomials in the top-cost digit block are needed to reconstruct the word. -/
theorem count_from_projected_template_polynomials {I L Y : Type*} [Finite L] {m s n e : ℕ}
    (H : Y → BitVector n → ZMod 2) (M : BitVector n →ₗ[ZMod 2] BitVector e)
    (hker : LinearMap.ker M = templateStabilizer H)
    (word : I → BitVector m → ZMod 2) (hword : Function.Injective word)
    (desc : I → L) (y : L → BitVector m → Y) (carry : L → BitVector m → BitVector n)
    (v : I → BitVector m → BitVector n) (coeff : I → Fin e → reedMullerCode m s)
    (hproj : ∀ i x, M (v i x) = fun j => (coeff i j).val x)
    (heval : ∀ i x, word i x = H (y (desc i) x) (v i x + carry (desc i) x)) :
    Nat.card I ≤ Nat.card L * 2^(e*(∑ j ∈ range (s+1), m.choose j)) := by
  classical
  let enc (i : I) := (desc i, coeff i)
  have henc : Function.Injective enc := by
    intro i i' he
    have hd := congrArg Prod.fst he
    have hc := congrArg Prod.snd he
    apply hword
    funext x
    rw [heval, heval]
    change desc i = desc i' at hd
    change coeff i = coeff i' at hc
    rw [hd]
    have hv : v i x-v i' x ∈ templateStabilizer H := by
      rw [← hker, LinearMap.mem_ker, map_sub, hproj, hproj, hc, sub_self]
    have hs : H (y (desc i') x) (v i' x + carry (desc i') x + (v i x-v i' x)) =
        H (y (desc i') x) (v i' x + carry (desc i') x) :=
      hv (y (desc i') x) (v i' x + carry (desc i') x)
    rw [show v i' x + carry (desc i') x + (v i x-v i' x) = v i x + carry (desc i') x by abel] at hs
    exact hs
  have hCard := Nat.card_le_card_of_injective enc henc
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin,
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := reedMullerCode m s),
    Nat.card_zmod, reedMuller_finrank_eq_binomial_sum, ← pow_mul] at hCard
  simpa only [mul_comm e] using hCard

open Lean in
run_cmd do
  for ax in ← collectAxioms ``count_from_projected_template_polynomials do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
