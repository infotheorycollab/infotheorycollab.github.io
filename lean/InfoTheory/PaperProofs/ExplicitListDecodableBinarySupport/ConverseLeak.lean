import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.ConverseBayes

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
open Real Set Filter Topology
open scoped Classical BigOperators




variable {Ω α β γ I : Type} [Fintype Ω] [Nonempty Ω] [Fintype β] [Fintype I]
    (X : Ω → α) (W : Ω → γ)

lemma joint_leak (Y : I → Ω → β) (l : I → ℝ)
    (h : (∑ i, l i) ≤ av (z X (fun w i => Y i w))) :
    (∑ i, l i) ≤ av (z trivObs W) + ∑ i, av (z (pair X W) (Y i)) := by
  let Z := fun w i => Y i w
  have he := chain_le X Z W
  have hc : av (z X W) ≤ av (z trivObs W) := by
    let e := cell W
    have h₁ : z X W = z X e := by
      funext w
      have h : size (pair X W) w = size (pair X e) w :=
        size_eq w (fun x => by simp [pair,e,cell_eq])
      rw [z,z,h]
    have h₂ : z trivObs W = z trivObs e := by
      funext w
      rw [z_triv,z_triv,size_eq (u:=e) (v:=W) w (fun _ => cell_eq W _ _)]
    rw [h₁,h₂]
    exact condition_reduces _ _ _ (fun _ _ _ => rfl)
  exact h.trans (he.trans (add_le_add hc (vector_le _ Z)))

lemma mass_leak (Y : I → Ω → β) (l : I → ℝ)
    (h : (∑ i, l i) ≤ av (z X (fun w i => Y i w)))
    (hh : ∀ i, av (fun w => exp (z (pair X W) (Y i) w - l i)) ≤ 1) :
    ∑ i, av (fun w => max (l i - z (pair X W) (Y i) w) 0) ≤
      av (z trivObs W) + Fintype.card I := by
  have hi (i : I) : av (fun w => max (l i-z (pair X W) (Y i) w) 0) ≤
      l i - av (z (pair X W) (Y i)) + 1 := by
    let g := z (pair X W) (Y i)
    have he : (fun w => max (l i-g w) 0) = fun w =>
        l i-g w + max (g w-l i) 0 := by
      funext w; rcases le_total (g w) (l i) with h|h
      · rw [max_eq_left (by linarith),max_eq_right (by linarith)];ring
      · rw [max_eq_right (by linarith),max_eq_left (by linarith)];ring
    change av (fun w => max (l i-g w) 0) ≤ _
    rw [he,av_add,av_sub,av_const]
    exact add_le_add_right (positive_log (hh i)) _
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_univ,mul_one] at he
  linarith [joint_leak X W Y l h]

lemma conditional_uniform_bound (Y : Ω → β) (B : Ω → Finset β)
    (hb : ∀ x w, X x = X w → B x = B w) {K : ℕ} (hk : 0 < K)
    (hc : ∀ w, (B w).card ≤ K) (hy : ∀ w, Y w ∈ B w) :
    av (fun w => exp (z (pair X W) Y w - log K)) ≤ 1 := by
  simpa only [hy,ite_true] using list_ratio (pair X W) Y B
    (fun x w h => hb x w (congrArg Prod.fst h)) hk hc


open Lean in
run_cmd do
  for n in #[``joint_leak, ``mass_leak, ``conditional_uniform_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Converse
end
