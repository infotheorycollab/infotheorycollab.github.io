import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Gibbs

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Gibbs
open Real Set Measured Increment
open scoped Classical
variable {U D : Type} [Fintype U] [Fintype D]

/-- Exponential of a vector-state log expectation in a spectral basis.
An occupied zero eigenvalue makes the score zero. -/
def exponent (m s : D → ℝ) :=
  if supported m s then exp (∑ i, m i * log (s i)) else 0

lemma expo_nn (m s : D → ℝ) : 0 ≤ exponent m s := by
  unfold exponent
  split
  · exact (exp_pos _).le
  exact le_rfl

lemma mix_simplex {M : U → D → ℝ} {p : U → ℝ} (hp : p ∈ stdSimplex ℝ U)
    (hm : ∀ u, M u ∈ stdSimplex ℝ D) : mix M p ∈ stdSimplex ℝ D := by
  refine ⟨fun i => Finset.sum_nonneg fun u _ => mul_nonneg (hp.1 u) ((hm u).1 i),?_⟩
  unfold mix
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,(hm _).2,mul_one,hp.2]

lemma value {M : U → D → ℝ} {p : U → ℝ} (hp : p ∈ stdSimplex ℝ U)
    {s : D → ℝ} (hs : supported p (fun u => exponent (M u) s)) :
    variational p (fun u => exponent (M u) s) =
      (∑ i, mix M p i * log (s i)) - energy p := by
  have hh (u : U) : p u * (log (exponent (M u) s) - log (p u)) =
      (∑ i, p u*M u i * log (s i)) - phi (p u) := by
    rcases (hp.1 u).eq_or_lt with h|h
    · simp [← h,phi]
    have ho : supported (M u) s := by
      by_contra hn
      simpa [exponent,hn] using hs u h
    simp [exponent,ho,phi,mul_sub,Finset.mul_sum,mul_assoc]
  unfold variational
  simp only [hh,Finset.sum_sub_distrib,energy,mix,Finset.sum_mul]
  rw [Finset.sum_comm]

lemma dominates {M : U → D → ℝ} {p : U → ℝ} (hp : p ∈ stdSimplex ℝ U)
    (hm : ∀ u, M u ∈ stdSimplex ℝ D) {s : D → ℝ}
    (hs : supported p (fun u => exponent (M u) s)) : supported (mix M p) s := by
  intro i hi
  have hx : ∃ u, 0 < p u*M u i := by
    by_contra! hn
    exact hi.not_ge (Finset.sum_nonpos fun u _ => hn u)
  obtain ⟨u,hu⟩ := hx
  have h : 0 < p u ∧ 0 < M u i := by
    rcases (hp.1 u).eq_or_lt with e|e
    · simp [← e] at hu
    rcases ((hm u).1 i).eq_or_lt with z|z
    · simp [← z] at hu
    exact ⟨e,z⟩
  by_contra hn
  have ho : ¬supported (M u) s := fun f => hn (f i h.2)
  simpa [exponent,ho] using hs u h.1

lemma klein {M : U → D → ℝ} {p : U → ℝ} (hp : p ∈ stdSimplex ℝ U)
    (hm : ∀ u, M u ∈ stdSimplex ℝ D) {s : D → ℝ} (hs : s ∈ stdSimplex ℝ D)
    (hd : supported p (fun u => exponent (M u) s)) :
    variational p (fun u => exponent (M u) s) ≤ gain M p := by
  have h := upper (mix_simplex hp hm) hs.1 (dominates hp hm hd)
  rw [hs.2,exp_le_one_iff] at h
  simp only [variational,mul_sub,Finset.sum_sub_distrib] at h
  rw [value hp hd,gain]
  exact sub_le_sub (sub_nonpos.mp h) le_rfl

lemma attains {M : U → D → ℝ} {p : U → ℝ} (hp : p ∈ stdSimplex ℝ U)
    (hm : ∀ u, M u ∈ stdSimplex ℝ D) :
    supported p (fun u => exponent (M u) (mix M p)) ∧
    gain M p = variational p (fun u => exponent (M u) (mix M p)) := by
  have ht : supported p (fun u => exponent (M u) (mix M p)) := by
    intro u hu
    have hs : supported (M u) (mix M p) := fun i hi =>
      (mul_pos hu hi).trans_le (positive hp.1 (fun v => (hm v).1) u i)
    simpa only [exponent,if_pos hs] using exp_pos (∑ i, M u i * log (mix M p i))
  exact ⟨ht,(value hp ht).symm⟩

open Lean in
run_cmd do
  for n in #[``expo_nn, ``mix_simplex, ``value, ``dominates, ``klein, ``attains] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Gibbs
end
