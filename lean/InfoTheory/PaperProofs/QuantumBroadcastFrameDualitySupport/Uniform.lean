import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.BinaryWitness

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Spectral Measured TwoBasis
open scoped Classical

namespace Measured
variable {U D : Type} [Fintype U] [Fintype D] [Nonempty U]

theorem positive_optimizer (A : Measured.Spectral U D) {p : U → ℝ}
    (hp : p ∈ laws Finset.univ) (hp' : ∀ u, 0 < p u)
    (hm : ∀ q ∈ laws Finset.univ, A.F q ≤ A.F p) :
    IsGreatest (range (entry (A.M p) p)) (A.F p) := by
  obtain ⟨r,hr,h⟩ := optimum A (Finset.univ_nonempty : (Finset.univ : Finset U).Nonempty)
  let c : U → ℝ := fun _ => A.F p
  have hc (q : U → ℝ) (hq : face Finset.univ q) :
      gain (A.M p) q - cost q c ≤ gain (A.M p) p - cost p c := by
    have hl := (h q hq).trans (mul_le_mul_of_nonneg_left (hm r hr)
      (Finset.sum_nonneg fun i _ => hq.1 i))
    simp only [cost,c,← Finset.sum_mul,hp.2,one_mul,A.exact_gain p hp.1.1]
    linarith only [A.measured p q hp.1.1 hq.1,hl]
  have hmax (i : U) : entry (A.M p) p i ≤ A.F p :=
    (stationarity hp.1 (A.nonneg p) (A.total p) hc (Finset.mem_univ i)).1 (hp' i)
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ (entry (A.M p) p) Finset.univ_nonempty
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i hi =>
    mul_le_mul_of_nonneg_left (hu i hi) (hp.1.1 i)
  rw [← Finset.sum_mul,hp.2,one_mul] at he
  refine ⟨⟨u,le_antisymm (hmax _) ((equal_weights A p hp.1.1).trans_le he)⟩,?_⟩
  rintro _ ⟨i,rfl⟩
  exact hmax i

end Measured

namespace CQ.Bases
variable {d : ℕ} [NeZero d] (a : Bases (Fin 2) d)

/-- In particular for BB84, every binary assignment has the exact dual value
at the uniform weights. No numerical comparison is required at length one. -/
theorem uniform_exact (hd : 2 ≤ d) (hm : a.MUB) (f : Fin 2 → Fin d) :
    let A := ((family a.channel).choose f).model
    IsGreatest (range (entry (A.M (coin (1/2))) (coin (1/2))))
      (Real.log 2 - g (1/(d:ℝ))) := by
  let E := (family a.channel).choose f
  have hv : (family a.channel).Pure a.vec := fun _ _ _ _ => rfl
  have hi : 1/(d:ℝ) ∈ Icc (0:ℝ) 1 := by
    have hd' : (1:ℝ) < d := by exact_mod_cast hd
    exact ⟨by positivity,(div_le_iff₀ (by positivity : (0:ℝ)<d)).mpr (by linarith)⟩
  have hc : Family.cross a.vec f = Complex.ofReal (1/(d:ℝ)) := by
    rw [a.cross_eq]
    simpa using hm 0 1 (by decide) (f 0) (f 1)
  have hp : ∀ i, 0 < coin (1/2) i := by
    intro i
    fin_cases i <;> norm_num [coin]
  have he : E.objective (coin (1/2)) = Real.log 2 - g (1/(d:ℝ)) := by
    unfold E
    rw [Ensemble.objective,Family.state_columns _ hv,Family.coin_energy,
      binary_entropy _ (Family.unit_columns _ hv _) hc (by constructor <;> norm_num) hi,
      show 1-4*(1-1/(d:ℝ))*(1/2:ℝ)*(1-1/2) = 1/(d:ℝ) by ring]
    rw [show Real.binEntropy (1/2) = Real.log 2 by simp [one_div]]
    ring
  rw [← he]
  refine positive_optimizer E.model ⟨⟨fun i => (hp i).le,by simp⟩,by
    norm_num [coin,Fin.sum_univ_two]⟩ hp ?_
  intro q hq
  obtain ⟨h₀,hq'⟩ := Family.coin_form (show q ∈ stdSimplex ℝ (Fin 2) from ⟨hq.1.1,hq.2⟩)
  change E.objective q ≤ E.objective _
  rw [he]
  unfold E
  rw [Ensemble.objective,Family.state_columns _ hv,hq',Family.coin_energy,
    sub_neg_eq_add,add_comm]
  exact binary_upper _ (Family.unit_columns _ hv _) hc h₀ ⟨hi.1,le_rfl⟩ hi.2

end CQ.Bases

open Lean in
run_cmd do
  for n in #[``Measured.positive_optimizer,``CQ.Bases.uniform_exact] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
