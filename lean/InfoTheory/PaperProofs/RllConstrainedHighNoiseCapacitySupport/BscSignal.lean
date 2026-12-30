import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.BscProduct

/-! Evaluating the squared conditional-mean numerator by two independent
copies of the input window. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable {n : ℕ} (P : ProbDist (Words (n+1)))
  (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
local notation "W" => bsc p hp hu

def doubleSignal (t : ℝ) (x z : Words (n+1)) :=
  spin (bitAt n x)*spin (bitAt n z)*
      ∏ i : Fin n, (1+t*spin (front n x i)*spin (front n z i))

lemma squared_signal :
    ∑ y, (2:ℝ)^n*(signAt W P y)^2 =
    av P (fun x => av P (fun z => doubleSignal ((1-2*p)^2) x z)) := by
  have he (y : Words n) :
      (2:ℝ)^n*(signAt W P y)^2 =
      av P (fun x => av P (fun z =>
        spin (bitAt n x)*spin (bitAt n z)*((2:ℝ)^n*
        ((W).power n).trans (front n x) y*((W).power n).trans (front n z) y))) := by
    unfold signAt av
    rw [pow_two,sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl (fun x _ => sum_congr rfl (fun z _ => by ring))
  simp_rw [he]
  unfold doubleSignal av
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← mul_sum,← mul_sum,bsc_overlap_formula]

def crossSite (i : Fin n) (x : Words (n+1)) := spin (front n x i)*spin (bitAt n x)

lemma double_signal_bound {t : ℝ} (ht : 0 ≤ t) (hs : n*t ≤ 1)
    (x z : Words (n+1)) :
    doubleSignal t x z ≤
      spin (bitAt n x)*spin (bitAt n z) +
      t*(∑ i, crossSite i x*crossSite i z) + (n:ℝ)^2*t^2 := by
  let g := fun i : Fin n => t*spin (front n x i)*spin (front n z i)
  have he : ∀ b, |spin b| = 1 := by intro b; cases b <;> norm_num [spin]
  have h := product_remainder (s := univ) ht (by simpa using hs) g
    (fun i => by simp [g,abs_mul,he,abs_of_nonneg ht])
  rw [card_univ,Fintype.card_fin] at h
  let s := spin (bitAt n x)*spin (bitAt n z)
  have hi : |s| = 1 := by unfold s; rw [abs_mul,he,he,one_mul]
  have hc :
      s*(1+∑ i, g i) = s + t*(∑ i, crossSite i x*crossSite i z) := by
    rw [mul_add,mul_one,mul_sum,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    unfold g s crossSite
    ring
  have hd : |s*((∏ i, (1+g i))-(1+∑ i, g i))| ≤ (n:ℝ)^2*t^2 := by
    rw [abs_mul,hi,one_mul]
    exact h
  rw [mul_sub,hc] at hd
  exact sub_le_iff_le_add'.mp (abs_le.mp hd).2

lemma signal_energy (hs : n*(1-2*p)^2 ≤ 1) :
    ∑ y, (2:ℝ)^n*(signAt W P y)^2 ≤
      (av P (fun x => spin (bitAt n x)))^2 +
      (1-2*p)^2*(∑ i, (av P (crossSite i))^2) + (n:ℝ)^2*((1-2*p)^2)^2 := by
  rw [squared_signal]
  have hb : av P (fun x => av P (fun z => doubleSignal ((1-2*p)^2) x z)) ≤
      av P (fun x => av P (fun z => spin (bitAt n x)*spin (bitAt n z) +
      (1-2*p)^2*(∑ i, crossSite i x*crossSite i z) + (n:ℝ)^2*((1-2*p)^2)^2)) := by
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (P.nonneg x)
    apply sum_le_sum
    exact fun z _ => mul_le_mul_of_nonneg_left (double_signal_bound (sq_nonneg _) hs x z) (P.nonneg z)
  apply hb.trans_eq
  have he (f : Words (n+1) → ℝ) : av P (fun x => f x*av P f) = (av P f)^2 := by
    rw [pow_two]
    conv => lhs; unfold av
    simp only [← mul_assoc,← sum_mul]
    rfl
  simp only [av_add,av_const,av_scale,av_sum]
  rw [he (fun x => spin (bitAt n x))]
  simp only [he]

end
run_cmd do
  for result in #[``squared_signal, ``double_signal_bound, ``signal_energy] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
