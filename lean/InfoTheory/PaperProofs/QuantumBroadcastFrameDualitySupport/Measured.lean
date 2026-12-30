import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Increment

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace Measured
open Increment
variable {U D : Type} [Fintype U] [Fintype D]

def mix (M : U → D → ℝ) (p : U → ℝ) (i : D) := ∑ u, p u*M u i
def energy {I : Type} [Fintype I] (p : I → ℝ) := ∑ i, phi (p i)
def gain (M : U → D → ℝ) (p : U → ℝ) := energy (mix M p) - energy p
def cost (p c : U → ℝ) := ∑ u, p u*c u
def bump (p : U → ℝ) (a : U) (t : ℝ) (u : U) := p u + if a=u then t else 0

def face (s : Finset U) (p : U → ℝ) : Prop :=
  (∀ u, 0 ≤ p u) ∧ ∀ u, u ∉ s → p u = 0

lemma bump_face {p : U → ℝ} {s : Finset U} (h : face s p)
    {a : U} (ha : a ∈ s) {t : ℝ} (ht : 0 < t) : face s (bump p a t) := by
  refine ⟨fun u => add_nonneg (h.1 u) (by split <;> positivity),fun u hu => ?_⟩
  have he : a ≠ u := by rintro rfl; exact hu ha
  simp [bump,h.2 _ hu,he]

lemma bump_values (M : U → D → ℝ) (p c : U → ℝ) (a : U) (t : ℝ) :
    gain M (bump p a t) - cost (bump p a t) c = gain M p - cost p c +
      (∑ i, delta (mix M p i) (t*M a i)) - delta (p a) t - t*c a := by
  have hm (i : D) : mix M (bump p a t) i = mix M p i + t*M a i := by
    simp [mix,bump,add_mul,ite_mul,Finset.sum_add_distrib]
  have hc : cost (bump p a t) c = cost p c + t*c a := by
    simp [cost,bump,add_mul,ite_mul,Finset.sum_add_distrib]
  have he (u : U) : phi (bump p a t u) = phi (p u) +
      if a=u then delta (p a) t else 0 := by
    by_cases h : a=u
    · subst u; simp [bump,delta]
    simp [bump,h]
  rw [hc]
  simp only [gain,energy,he,hm,Finset.sum_add_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  unfold delta
  rw [Finset.sum_sub_distrib]
  ring

lemma positive {p : U → ℝ} {M : U → D → ℝ} (hp : ∀ u, 0 ≤ p u)
    (hM : ∀ u i, 0 ≤ M u i) (u : U) (i : D) :
    p u*M u i ≤ mix M p i :=
  Finset.single_le_sum (f := fun a => p a*M a i)
    (fun _ _ => mul_nonneg (hp _) (hM _ _)) (Finset.mem_univ _)

lemma stationarity {p c : U → ℝ} {M : U → D → ℝ} {s : Finset U}
    (hp : face s p) (hM : ∀ u i, 0 ≤ M u i) (hm : ∀ u, ∑ i, M u i = 1)
    (h : ∀ q, face s q → gain M q - cost q c ≤ gain M p - cost p c)
    {a : U} (ha : a ∈ s) :
    (0 < p a → (∑ i, M a i*log (mix M p i)) - log (p a) ≤ c a) ∧
    (p a = 0 → ∀ i, 0 < M a i → mix M p i = 0) := by
  have hd (t : ℝ) (ht : 0 < t) :
      (∑ i, delta (mix M p i) (t*M a i)) ≤ delta (p a) t + t*c a := by
    have hv := h _ (bump_face hp ha ht)
    rw [bump_values] at hv
    linarith
  constructor
  · intro hpa
    exact occupied (hM a) (hm a) (fun i hi =>
      (mul_pos hpa hi).trans_le (positive hp.1 hM a i)) hpa hd
  intro hpa
  rw [hpa] at hd
  exact omitted (hM a) (hm a)
    (fun i => Finset.sum_nonneg fun _ _ => mul_nonneg (hp.1 _) (hM _ _)) hd

end Measured

open Lean in
run_cmd do
  for n in #[``Measured.stationarity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
