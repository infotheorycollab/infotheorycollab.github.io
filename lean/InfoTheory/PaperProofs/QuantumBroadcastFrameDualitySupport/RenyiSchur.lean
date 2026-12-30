import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Overlap

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace Renyi
open Measured
variable {U : Type} [Fintype U]

def unit (α : ℝ) := {r : U → ℝ | (∀ i, 0 ≤ r i) ∧ ∑ i, r i ^ α = 1}
def root (α : ℝ) (q : U → ℝ) := fun i => q i ^ α⁻¹

lemma lift {α : ℝ} (h : 1 < α) :
    root (U:=U) α '' stdSimplex ℝ U = unit α := by
  have hp : α ≠ 0 := by linarith
  ext r
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨fun i => rpow_nonneg (hq.1 i) _,by simp only [root,rpow_inv_rpow (hq.1 _) hp,hq.2]⟩
  rintro ⟨ha,hb⟩
  exact ⟨fun i => r i ^ α,⟨fun i => rpow_nonneg (ha i) _,hb⟩,
    funext fun i => rpow_rpow_inv (ha i) hp⟩

def quadratic (K : U → U → ℝ) (r : U → ℝ) := ∑ u, ∑ v, r u*r v*K u v

lemma schur (K : U → U → ℝ) (h : ∀ u v, K u v = K v u) (hk : ∀ u v, 0 ≤ K u v)
    {C : ℝ} (ht : ∀ v, ∑ u, K u v = C) (r : U → ℝ) (hr : ∑ u, r u ^ 2 = 1) :
    quadratic K r ≤ C := by
  have hv : ∑ u, ∑ v, r v ^ 2 * K u v = C := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,ht,← Finset.sum_mul,hr,one_mul]
  have hu : ∑ u, ∑ v, r u ^ 2 * K u v = C := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ =>
      congrArg (r u ^ 2 * ·) (h u v)).trans hv
  have hl (u v : U) : 2 * (r u*r v*K u v) ≤ r u^2*K u v + r v^2*K u v := by
    linarith only [mul_nonneg (sq_nonneg (r u-r v)) (hk u v)]
  have hb := Finset.sum_le_sum (s:=Finset.univ) fun u _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun v _ => hl u v
  simp only [← Finset.mul_sum _ _ (2:ℝ),Finset.sum_add_distrib,hu,hv] at hb
  unfold quadratic
  linarith only [hb]

variable {n : ℕ}

theorem bb84 (P : (Fin n → Bool) → (Fin n → Bool) → ℝ)
    (hP : ∀ u v, P u v ≤ kernel (1/2) u v)
    (r : (Fin n → Bool) → ℝ) (hr : ∀ u, 0 ≤ r u) (hs : ∑ u, r u ^ 2 = 1) :
    quadratic P r ≤ (3/2)^n := by
  apply le_trans _ (schur (kernel (1/2)) _ _ _ r hs)
  · exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hP u v) (mul_nonneg (hr u) (hr v))
  · exact fun u v => Finset.prod_congr rfl fun i _ => by rw [eq_comm (a:=u i) (b:=v i)]
  · exact fun u v => Finset.prod_nonneg fun i _ => by split <;> norm_num
  intro v
  rw [total_kernel]
  norm_num

theorem local_attains (n : ℕ) :
    ∃ r : (Fin n → Bool) → ℝ, (∀ u, 0 ≤ r u) ∧ (∑ u, r u ^ 2 = 1) ∧
      quadratic (kernel (1/2)) r = (3/2)^n := by
  let c := (Fintype.card (Fin n → Bool) : ℝ)
  have hc : 0 < c := by unfold c; positivity
  let t := sqrt (1/c)
  have ht : t^2 = 1/c := sq_sqrt (by positivity)
  have hs : ∑ _u : Fin n → Bool, t^2 = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ht]
    exact mul_div_cancel₀ _ hc.ne'
  refine ⟨fun _ => t,fun _ => sqrt_nonneg _,hs,?_⟩
  unfold quadratic
  rw [Finset.sum_comm]
  simp only [← sq,← Finset.mul_sum,total_kernel,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [ht,← mul_assoc,one_div,inv_mul_cancel₀ hc.ne',one_mul]
  norm_num

end Renyi

open Lean in
run_cmd do
  for n in #[``Renyi.lift, ``Renyi.bb84, ``Renyi.local_attains] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
