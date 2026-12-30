import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ForecastMass

/-! Retaining the constant and linear terms of a product on a small
window. No asymptotic approximation is used in the finite estimate. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section

lemma product_remainder {A : Type} {s : Finset A} {t : ℝ}
    (ht : 0 ≤ t) (hs : (s.card:ℝ)*t ≤ 1) (f : A → ℝ) (hf : ∀ i, |f i| ≤ t) :
    |∏ i ∈ s, (1+f i) - (1+∑ i ∈ s, f i)| ≤ (s.card:ℝ)^2*t^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha,Nat.cast_succ] at hs
    rw [prod_insert ha,sum_insert ha,card_insert_of_notMem ha,Nat.cast_succ]
    have hh : (s.card:ℝ)*t ≤ 1 := by linarith
    let P := ∏ i ∈ s, (1+f i)
    let S := ∑ i ∈ s, f i
    have he : (1+f a)*P-(1+(f a+S)) = (1+f a)*(P-(1+S))+f a*S := by ring
    have hu : |S| ≤ (s.card:ℝ)*t := by
      apply (abs_sum_le_sum_abs _ _).trans
      simpa using sum_le_sum (s := s) (fun i _ => hf i)
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have h1 : |1+f a| ≤ 1+t :=
      (abs_add_le _ _).trans (by rw [abs_one]; exact add_le_add le_rfl (hf a))
    apply (add_le_add (mul_le_mul h1 (ih hh) (abs_nonneg _) (by positivity))
      (mul_le_mul (hf a) hu (abs_nonneg _) ht)).trans
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (s.card:ℝ)*t^2 by positivity),
      sq_nonneg t]

variable {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
local notation "W" => bsc p hp hu

lemma bsc_floor (x y : Words n) :
    1-n*|1-2*p| ≤ (2:ℝ)^n*((W).power n).trans x y := by
  have ha : |1-2*p| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have he : ∏ i : Fin n, 2*(W).trans (x i) (y i) = (2:ℝ)^n*((W).power n).trans x y := by
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    rfl
  rw [← he]
  have ht := one_add_mul_le_pow (show (-2:ℝ) ≤ -|1-2*p| by linarith) n
  rw [mul_neg,← sub_eq_add_neg,← sub_eq_add_neg] at ht
  apply ht.trans
  rw [show (1-|1-2*p|)^n = ∏ _i : Fin n, (1-|1-2*p|) by simp]
  apply prod_le_prod₀ (fun _ _ => sub_nonneg.mpr ha)
  intro i _
  dsimp only [bsc]
  split <;> linarith [le_abs_self (1-2*p),neg_le_abs (1-2*p)]

lemma bsc_overlap_formula (x z : Words n) :
    ∑ y, (2:ℝ)^n*((W).power n).trans x y*((W).power n).trans z y =
      ∏ i : Fin n, (1+(1-2*p)^2*spin (x i)*spin (z i)) := by
  have he (y : Words n) :
      (2:ℝ)^n*((W).power n).trans x y*((W).power n).trans z y =
      ∏ i : Fin n, 2*(W).trans (x i) (y i)*(W).trans (z i) (y i) := by
    simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    rfl
  simp_rw [he]
  rw [← Fintype.prod_sum (fun i b => 2*(W).trans (x i) b * (W).trans (z i) b)]
  apply prod_congr rfl
  intro i _
  cases hx : x i <;> cases hz : z i <;> simp [bsc] <;> norm_num [spin] <;> ring

end
run_cmd do
  for result in #[``product_remainder, ``bsc_floor, ``bsc_overlap_formula] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
