import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Score
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.DecoderBound

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {v : V} {P : Law (V → Bool)} {r t τ : ℝ}

lemma score_bound (g : Fin n → V) (v : V) (T : DecisionTree n) (B : V → Bool) :
    |score g v (treeSign T) B| ≤ 1 := by
  apply Law.bound
  intro X
  simp [char2,treeSign,abs_mul,abs_bitSign]

lemma twoAbs {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (a+b)/2 * x + (a-b)/2 * y ≤ max a b := by
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (show 0 ≤ a+b by linarith)
  rcases le_total a b with h|h
  · rw [max_eq_right h]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hy).1 (sub_nonneg.mpr h)]
  · rw [max_eq_left h]
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hy).2 (sub_nonneg.mpr h)]

lemma D4_nonneg (hr : 0 ≤ r) (hr' : r ≤ 1/4) : 0 ≤ D4 r :=
  sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) _)

lemma Useful.tree (h : Useful v r (max (offsetBias r) 0) P) (hv : v ≠ 0)
    (hr : 0 ≤ r) (hr' : r ≤ 1/4) {g : Fin n → V}
    (ha : Avoids v (active g)) (T : DecisionTree n) (ht : T.depth ≤ 4) :
    P.avg (score g v (treeSign T)) ≤ psi r := by
  have hz := (deviation g v P (max (offsetBias r) 0) (D4 r)).tree
    (le_refl 0) (fun U hu => by rw [h.mono hv ha U hu,abs_zero]) T ht
  rw [mul_zero, abs_nonpos_iff] at hz
  simp only [deviation] at hz
  have hb := twoAbs (D4_nonneg hr hr') (le_max_right (offsetBias r) 0)
    (score_bound g v T (fun _ => false)) (score_bound g v T (fun _ => true))
  rw [max_left_comm, max_eq_left (D4_nonneg hr hr'),max_comm (offsetBias r) (D4 r)] at hb
  unfold psi
  linarith

lemma Useful.decoder (h : Useful v r (max (offsetBias r) 0) P) (hv : v ≠ 0)
    (hr : 0 ≤ r) (hr' : r ≤ 1/4) {g : Fin n → V}
    (ha : Avoids v (active g)) (D : RandAdaptiveDecoder k n 4) (i : Fin k) :
    P.avg (score g v (reply D i)) ≤ psi r := by
  have he (B : V → Bool) :
      score g v (reply D i) B = ∑ ω, D.weight i ω * score g v (treeSign (D.tree i ω)) B := by
    unfold reply score
    simp only [mul_sum,Law.sum]
    refine sum_congr rfl (fun ω _ => ?_)
    simp only [mul_left_comm _ (D.weight i ω),Law.scale]
  rw [show score g v (reply D i) = _ from funext he, P.sum]
  calc
    _ ≤ ∑ ω, D.weight i ω * psi r := by
      apply sum_le_sum
      intro ω _
      rw [P.scale]
      exact mul_le_mul_of_nonneg_left (h.tree hv hr hr' ha _ (D.depth_le i ω))
        (D.weight_nonneg _ _)
    _ = _ := by rw [← sum_mul,D.weight_sum,one_mul]

open Lean in
run_cmd do
  for nm in #[``score_bound, ``twoAbs, ``D4_nonneg, ``Useful.tree, ``Useful.decoder] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
