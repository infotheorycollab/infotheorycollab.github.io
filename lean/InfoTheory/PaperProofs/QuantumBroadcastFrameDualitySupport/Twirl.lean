import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.WordState
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Covariant

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
open Set Matrix Spectral
open scoped Classical Matrix
variable {G X Y L : Type} {d n : ℕ} [Fintype G] [Nonempty G] [Fintype L] [Fintype Y]
variable {N : Channel X Y d} (a : Action N G)

lemma bits_conjugate {D : Type} [Fintype D] [DecidableEq D]
    (U M : Op D) (hu : Uᴴ * U = 1) : bits (U*M*Uᴴ) = bits M := by
  unfold bits negS
  rw [charpoly_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul]

lemma bits_mixed (d n : ℕ) (hd : 0 < d) :
    bits (((d:ℂ)^n)⁻¹ • (1 : Op (Fin n → Fin d))) = (n:ℝ)*log2 d := by
  let c := ((d:ℝ)^n)⁻¹
  have hc : ((d:ℂ)^n)⁻¹ = (c:ℂ) := by simp [c]
  rw [bits,hc,projector Matrix.isHermitian_one (by simp),Matrix.trace_one]
  have hn : (d:ℝ)^n ≠ 0 := by positivity
  have eq : ((d:ℂ)^n).re = (d:ℝ)^n := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.ofReal_re]
  simp [c,Fintype.card_fun,Real.log_inv,Real.log_pow,InfoTheory.log2,eq]
  field_simp

lemma shifted_input (xs : List (Input L X)) (l : L) (g : Choices G xs) :
    inputs (shifted a xs) (l,g) =
      (fun i => act a g (inputs xs l) (Fin.cast (shifted_length a xs) i)) := by
  funext i
  unfold inputs shifted
  erw [List.get_ofFn]
  all_goals rfl

lemma conditional_state (p : ProbDist L) (xs : List (Input L X)) (g : Choices G xs) :
    bits (average p (fun l => word (N:=N) (act a g (inputs xs l)))) =
    S p (block (second N) xs) := by
  rw [block_entropy]
  have he : average p (fun l => word (N:=N) (act a g (inputs xs l))) =
      wordOp a g * average p (fun l => word (N:=N) (inputs xs l)) * (wordOp a g)ᴴ := by
    simp [average,word_conjugate,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [he,bits_conjugate _ _ (word_unitary a _)]

lemma averaged (p : ProbDist L) (xs : List (Input L X)) :
    average (p.prod ProbDist.uniform) (fun z : L × Choices G xs =>
      word (N:=N) (act a z.2 (inputs xs z.1))) =
    (((d:ℂ)^xs.length)⁻¹ • (1 : Op (Fin xs.length → Fin d))) := by
  have he : ∑ l, (p.pmf l : ℂ) = 1 := by exact_mod_cast p.sum_one
  have hg : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [average,Fintype.sum_prod_type,ProbDist.prod,ProbDist.uniform,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,
    Complex.ofReal_inv,Complex.ofReal_pow,Choices,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← Finset.smul_sum,
    sum_word,← mul_smul,← Finset.sum_smul,← Finset.sum_mul,he,one_mul,one_div,div_pow]
  rw [← mul_div_assoc,inv_mul_cancel₀ (pow_ne_zero _ hg),one_div]

open Lean in
run_cmd do
  for n in #[``bits_conjugate, ``bits_mixed, ``shifted_input, ``conditional_state, ``averaged] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ
end
