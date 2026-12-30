import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Blocks

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace Measured
open Increment
variable {U D : Type} [Fintype U] [Fintype D]

def entry (M : U → D → ℝ) (w : U → ℝ) (u : U) :=
  (∑ i, M u i * log (mix M w i)) - log (w u)

/-- Relative entropy after preparation of the pure states, in the eigenbasis of
the comparison mixture. -/
def outputD (A : Spectral U D) (q w : U → ℝ) :=
  energy (mix (A.M q) q) - ∑ i, mix (A.M w) q i * log (mix (A.M w) w i)

def inputD (q w : U → ℝ) := energy q - ∑ u, q u*log (w u)

/-- The cited data processing input, restricted to classical input distributions
and the state preparation map. -/
def Lindblad (A : Spectral U D) := ∀ q ∈ laws (Finset.univ : Finset U),
  ∀ w ∈ laws (Finset.univ : Finset U), (∀ u, 0 < w u) → outputD A q w ≤ inputD q w

lemma average (M : U → D → ℝ) (q w : U → ℝ) :
    cost q (entry M w) =
      (∑ i, mix M q i * log (mix M w i)) - ∑ u, q u * log (w u) := by
  simp only [cost,entry,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  unfold mix
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

variable (A : Spectral U D)

theorem weak (hd : Lindblad A) {q w : U → ℝ}
    (hq : q ∈ laws Finset.univ) (hw : w ∈ laws Finset.univ)
    (hp : ∀ u, 0 < w u) :
    A.F q ≤ cost q (entry (A.M w) w) := by
  have h := hd q hq w hw hp
  unfold outputD inputD at h
  rw [← A.exact_gain q hq.1.1,gain,average]
  linarith only [h]

theorem equal_weights (q : U → ℝ) (hq : ∀ u, 0 ≤ q u) :
    A.F q = cost q (entry (A.M q) q) := by
  rw [← A.exact_gain q hq,gain,average]
  rfl

variable [Nonempty U]

theorem strong :
    ∃ p ∈ laws (Finset.univ : Finset U), ∃ w ∈ laws (Finset.univ : Finset U),
      (∀ u, 0 < w u) ∧
      (∀ q ∈ laws (Finset.univ : Finset U), A.F q ≤ A.F p) ∧
      (∀ u, entry (A.M w) w u ≤ A.F p) := by
  obtain ⟨p,hp,h⟩ := optimum A Finset.univ_nonempty
  have h₀ : ∀ q : U → ℝ, (∀ i, 0 ≤ q i) → A.F q ≤ (∑ i, q i) * A.F p :=
    fun q hq => h q ⟨hq,by simp⟩
  obtain ⟨w,c,hw,hpos,hc,he,hm⟩ := supporting A (A.F p) h₀ Finset.univ
  have ht := Finset.sum_pos (s:=Finset.univ) hpos Finset.univ_nonempty
  let v := (∑ u, w u)⁻¹ • w
  have hv : v ∈ laws Finset.univ := normal hw ht
  have h₁ (i : U) : 0 < v i := mul_pos (inv_pos.mpr ht) (hpos i (Finset.mem_univ _))
  have h₂ : A.F v = cost v c := by
    unfold v
    rw [A.homogeneous w hw.1 _ (inv_nonneg.mpr ht.le),he]
    simp only [cost,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  have h₃ (q : U → ℝ) (hq : face Finset.univ q) :
      gain (A.M v) q - cost q c ≤ gain (A.M v) v - cost v c := by
    rw [A.exact_gain v hv.1.1,h₂,sub_self]
    exact sub_nonpos.mpr ((A.measured v q hv.1.1 hq.1).trans (hm _ hq))
  refine ⟨p,hp,v,hv,h₁,fun q hq => ?_,fun u => ?_⟩
  · simpa only [hq.2,one_mul] using h q hq.1
  exact ((stationarity hv.1 (A.nonneg v) (A.total v) h₃ (Finset.mem_univ u)).1
    (h₁ u)).trans (hc u (Finset.mem_univ u))

theorem saddle (hd : Lindblad A) :
    ∃ p ∈ laws (Finset.univ : Finset U), ∃ w ∈ laws (Finset.univ : Finset U),
      (∀ u, 0 < w u) ∧
      (∀ q ∈ laws (Finset.univ : Finset U), A.F q ≤ A.F p) ∧
      (∀ u, entry (A.M w) w u ≤ A.F p) ∧
      (∀ v ∈ laws (Finset.univ : Finset U), (∀ u, 0 < v u) →
        ∃ u, A.F p ≤ entry (A.M v) v u) := by
  obtain ⟨p,hp,w,hw,hpos,hmax,hu⟩ := strong A
  refine ⟨p,hp,w,hw,hpos,hmax,hu,fun v hv hv₀ => ?_⟩
  obtain ⟨u,_,h⟩ := Finset.exists_max_image Finset.univ (entry (A.M v) v) Finset.univ_nonempty
  refine ⟨u,(weak A hd hp hv hv₀).trans ?_⟩
  have e := Finset.sum_le_sum (s:=Finset.univ) fun i hi =>
    mul_le_mul_of_nonneg_left (h i hi) (hp.1.1 i)
  rw [← Finset.sum_mul,hp.2,one_mul] at e
  exact e

end Measured

open Lean in
run_cmd do
  for n in #[``Measured.weak, ``Measured.equal_weights, ``Measured.saddle] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
