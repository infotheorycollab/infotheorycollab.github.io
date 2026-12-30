import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Conditional
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.TraceNorm

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
open Matrix Spectral Set
open scoped ComplexOrder Matrix Classical Kronecker
variable {L : Type} [Fintype L] [Nonempty L]

lemma pure_tag (q : Wire L) (hq : ∀ i, Atomic (q.atLabel i).mat) :
    S ProbDist.uniform (q.pair (label id)) = log2 (Fintype.card L) := by
  let c := (Fintype.card L:ℝ)⁻¹
  let P (i : L) := (q.atLabel i).mat ⊗ₖ point (Fintype.equivFin L i)
  let R (i : L) := (c:ℂ) • P i
  have ho (i j : L) (hij : i ≠ j) : R i * R j = 0 := by
    unfold R P
    rw [Matrix.smul_mul,Matrix.mul_smul,← mul_kronecker_mul,
      point_orth (fun h => hij ((Fintype.equivFin L).injective h))]
    ext x y
    simp
  have he (i : L) : negS (R i) = c * Real.log c := by
    have ha : Atomic (P i) := (hq i).prod (point_atomic _)
    rw [show R i = (c:ℂ) • P i from rfl,projector ha.herm ha.proj,ha.tr,Complex.one_re,mul_one]
  rw [entropy_pair]
  have hu : (ProbDist.uniform (α:=L)).pmf = fun _ => c := by simp [ProbDist.uniform,c]
  unfold average
  simp_rw [hu]
  change bits (∑ i, R i) = _
  rw [bits,orthogonal_sum R _ ho]
  simp [he,c,InfoTheory.log2]
  <;> field_simp

namespace Bases
variable (a : Bases (Fin 2) 2)

lemma aux_atomic (x : Fin 2 × Fin 2) : Atomic (a.memory.atLabel x).mat where
  herm := (a.memory.atLabel x).posSemidef.isHermitian.eq
  tr := (a.memory.atLabel x).trace_one
  proj := by
    let v := a.vec x.1 x.2
    have he : v ⬝ᵥ star v = 1 := by
      have ht := (a.aux x.1 x.2).trace_one
      change (vecMulVec (star v) v).trace = 1 at ht
      rw [trace_vecMulVec,dotProduct_comm] at ht
      exact ht
    change vecMulVec (star v) v * vecMulVec (star v) v = vecMulVec (star v) v
    rw [vecMulVec_mul_vecMulVec,he,one_smul]

lemma four_labels : log2 (Fintype.card (Fin 2 × Fin 2)) = 2 := by
  have h := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,InfoTheory.log2,
    Real.log_mul (by norm_num) (by norm_num),add_div,div_self h.ne']
  norm_num

theorem saturation_both (hm : a.MUB) :
    (1/2)*S ProbDist.uniform (label (id : Fin 2 × Fin 2 → _)) =
      S ProbDist.uniform (second a.channel id) ∧
    (1/2)*cond ProbDist.uniform (label id) a.memory =
      cond ProbDist.uniform (second a.channel id) a.memory := by
  constructor
  · rw [entropy_wire]
    have hh : average ProbDist.uniform
        (fun x => ((label (id : Fin 2 × Fin 2 → _)).atLabel x).mat) =
        (Fintype.card (Fin 2 × Fin 2):ℂ)⁻¹ • 1 := by
      simp only [average,ProbDist.uniform,one_div,Complex.ofReal_inv,Complex.ofReal_natCast,
        ← Finset.smul_sum]
      exact congrArg _ labels
    rw [hh]
    have hb := mixed_bits (Fin (Fintype.card (Fin 2 × Fin 2)))
    rw [Fintype.card_fin] at hb
    erw [hb]
    rw [four_labels,a.output,Nat.cast_ofNat,InfoTheory.log2,
      div_self (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2)))]
    norm_num
  exact saturation a hm ((pure_tag a.memory a.aux_atomic).trans four_labels)

end Bases
open Lean in
run_cmd do
  for n in #[``pure_tag,``Bases.aux_atomic,``Bases.saturation_both] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
end
