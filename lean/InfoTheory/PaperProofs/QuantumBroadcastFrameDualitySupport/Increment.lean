import InfoTheory.Known.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace Increment

def phi (x : ℝ) := x * log x
def delta (x y : ℝ) := phi (x+y) - phi x

lemma lower {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    y * (log x + 1) ≤ delta x y := by
  have h := log_le_sub_one_of_pos (div_pos hx (by linarith : 0 < x+y))
  rw [log_div hx.ne' (by linarith),le_sub_iff_add_le,le_div_iff₀ (by linarith)] at h
  unfold delta phi
  linarith only [h]

lemma upper {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    delta x y ≤ y * (log (x+y) + 1) := by
  have h := log_le_sub_one_of_pos (div_pos (show 0 < x+y by linarith) hx)
  rw [log_div (by linarith) hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at h
  unfold delta phi
  linarith only [h]

lemma crude {x r t : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (ht : 0 < t) :
    t * (r * log t + phi r) ≤ delta x (t*r) := by
  rcases hr.eq_or_lt with e|h
  · simp [← e,delta,phi]
  have he : t*(r*log t+phi r) = phi (t*r) := by
    unfold phi
    rw [log_mul ht.ne' h.ne']
    ring
  rw [he]
  rcases hx.eq_or_lt with e|a
  · simp [← e,delta,phi]
  have b := mul_pos ht h
  unfold delta phi
  linarith only [mul_le_mul_of_nonneg_left (log_le_log a (le_add_of_nonneg_right b.le)) a.le,
    mul_le_mul_of_nonneg_left (log_le_log b (le_add_of_nonneg_left a.le)) b.le]

variable {D : Type} [Fintype D] {r m : D → ℝ} {x c : ℝ}

/-- For an occupied label, a one-sided perturbation bounds the frame score.
No matrix derivative is needed. -/
theorem occupied (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1)
    (hm : ∀ i, 0 < r i → 0 < m i) (hx : 0 < x)
    (h : ∀ t : ℝ, 0 < t → (∑ i, delta (m i) (t*r i)) ≤ delta x t + t*c) :
    (∑ i, r i*log (m i)) - log x ≤ c := by
  have hf (t : ℝ) (ht : 0 < t) : (∑ i, r i*log (m i)) - c ≤ log (x+t) := by
    have hl (i : D) : t*(r i*log (m i) + r i) ≤ delta (m i) (t*r i) := by
      rcases (hr i).eq_or_lt with e|a
      · simp [← e,delta]
      linarith only [lower (hm i a) (mul_pos ht a).le]
    have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
    rw [← Finset.mul_sum,Finset.sum_add_distrib,hs] at hu
    apply le_of_mul_le_mul_left _ ht
    linarith only [hu,h t ht,upper hx ht.le]
  by_contra! hn
  let a := (∑ i, r i*log (m i)) - c
  have hp : x < exp a := (log_lt_iff_lt_exp hx).mp (by unfold a;linarith)
  have hv := hf ((exp a-x)/2) (by linarith)
  have h' : log (x+(exp a-x)/2) < a := by
    rw [log_lt_iff_lt_exp (by linarith)]
    linarith
  exact h'.not_ge hv

/-- An omitted label cannot put any mass on occupied output coordinates. -/
theorem omitted (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1)
    (hm : ∀ i, 0 ≤ m i)
    (h : ∀ t : ℝ, 0 < t → (∑ i, delta (m i) (t*r i)) ≤ delta 0 t + t*c)
    (k : D) (hk : 0 < r k) : m k = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne (hm k) (Ne.symm hn)
  let u := (∑ i, phi (r i)) + r k*(log (m k)+1) - phi (r k)
  let t := exp ((u-c-1)/r k)
  have ht : 0 < t := exp_pos _
  have hl (i : D) : t*(r i*log t+phi (r i)) +
      (if k=i then t*(r k*(log (m k)+1)-r k*log t-phi (r k)) else 0)
      ≤ delta (m i) (t*r i) := by
    by_cases e : k=i
    · subst i
      rw [if_pos rfl]
      linarith only [lower hp (mul_pos ht hk).le]
    rw [if_neg e,add_zero]
    exact crude (hm i) (hr i) ht
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,hs] at hu
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true] at hu
  have ht' : log t * r k = u-c-1 := by
    unfold t
    rw [log_exp,div_mul_cancel₀ _ hk.ne']
  unfold u at ht'
  have h' := h t ht
  simp only [delta,phi,zero_add,zero_mul,sub_zero] at h'
  unfold delta phi at hu
  unfold phi at ht'
  linarith only [hu,h',congrArg (fun z : ℝ => t*z) ht',ht]

end Increment

open Lean in
run_cmd do
  for n in #[``Increment.occupied, ``Increment.omitted] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
