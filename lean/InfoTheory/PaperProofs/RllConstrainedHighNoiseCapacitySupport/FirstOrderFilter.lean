import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderMoments
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.WindowLimit

/-! Forward recursion for the first-order input and the actual finite
past observations, valid for any binary-input memoryless channel. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable {B : Type} [Fintype B] (W : DMC Bool B) (S : StationaryInput)

lemma inputPast_slice (n : ℕ) (y : Fin n → B) (f : Bool → ℝ) :
    ∑ b, (inputPast W S n).pmf (b,y) * f b =
    av (S.law (n+1)) (fun x => (W.power n).trans (front n x) y * f (x (Fin.last n))) := by
  classical
  have h := inputPast_test W S n (fun p => if p.2 = y then f p.1 else 0)
  unfold av at h
  rw [Fintype.sum_prod_type] at h
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at h
  exact h

lemma FirstOrder.update (Q : FirstOrder) (n : ℕ) (y : Fin n → B) (z : B) (f : Bool → ℝ) :
    ∑ c, (inputPast W Q.source (n+1)).pmf (c,Fin.snoc y z) * f c =
    ∑ b, (inputPast W Q.source n).pmf (b,y) *
      (W.trans b z * ∑ c, Q.row b c * f c) := by
  rw [inputPast_slice W Q.source (n+1),inputPast_slice W Q.source n y
    (fun b => W.trans b z * ∑ c, Q.row b c * f c)]
  simp only [source]
  rw [Q.av_snoc]
  refine sum_congr rfl fun x _ => ?_
  have he (b : Bool) : front (n+1) (Fin.snoc x b) = x := by
    funext j
    simp [front]
  simp only [he, Fin.snoc_last, DMC.power, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    front, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  ring

def predict (n : ℕ) (y : Fin n → B) :=
  (∑ b, (inputPast W S n).pmf (b,y) * spin b) / (inputPast W S n).snd.pmf y

lemma predict_bound (n : ℕ) (y : Fin n → B) :
    |∑ b, (inputPast W S n).pmf (b,y) * spin b| ≤ (inputPast W S n).snd.pmf y := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  change _ ≤ ∑ b, (inputPast W S n).pmf (b,y)
  refine sum_le_sum fun b _ => ?_
  rw [abs_mul,abs_of_nonneg ((inputPast W S n).nonneg _)]
  cases b <;> simp [spin]

lemma predict_mass (n : ℕ) (y : Fin n → B) :
    (inputPast W S n).snd.pmf y * predict W S n y =
      ∑ b, (inputPast W S n).pmf (b,y) * spin b := by
  unfold predict
  by_cases h : (inputPast W S n).snd.pmf y = 0
  · rw [h,zero_mul]
    exact (abs_nonpos_iff.mp ((predict_bound W S n y).trans_eq h)).symm
  exact mul_div_cancel₀ _ h

lemma abs_predict (n : ℕ) (y : Fin n → B) : |predict W S n y| ≤ 1 := by
  unfold predict
  by_cases h : (inputPast W S n).snd.pmf y = 0
  · simp [h]
  have hp := lt_of_le_of_ne ((inputPast W S n).snd.nonneg y) (Ne.symm h)
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact predict_bound W S n y

lemma predict_av (n : ℕ) :
    av (inputPast W S n).snd (predict W S n) = S.bias := by
  have h := inputPast_test W S n (fun p => spin p.1)
  simp only [av_const] at h
  have h0 := S.moments.single (n+1) n (by omega)
  rw [← av_sign] at h0
  unfold av
  simp_rw [predict_mass]
  rw [sum_comm,← Fintype.sum_prod_type (fun p : Bool × (Fin n → B) =>
    (inputPast W S n).pmf p * spin p.1)]
  exact h.trans (by simpa [bitAt, Fin.last] using h0)

end
run_cmd do
  for result in #[``inputPast_slice, ``FirstOrder.update, ``predict_bound, ``predict_mass,
      ``abs_predict, ``predict_av] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
