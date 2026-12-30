import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertPacking
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
open Set Filter Topology InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open scoped Classical
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {V K t M n B : ℕ}

variable [Nonempty X] [Nonempty Z]

lemma choose_book (g : X → ℝ) : ∃ x, g x ≤ avg g := by
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  exact ⟨x,(avg_const (X:=X) (g x)).symm.le.trans
    (avg_mono fun i => hx i (Finset.mem_univ i))⟩

lemma union_le (p : Z → Prop) [DecidablePred p] :
    (if ∃ z, p z then (1:ℝ) else 0) ≤ ∑ z, if p z then 1 else 0 := by
  split
  · rename_i h
    obtain ⟨z,hz⟩ := h
    simpa [hz] using Finset.single_le_sum
      (f:=fun i => if p i then (1:ℝ) else 0) (fun i _ => by split <;> norm_num)
      (Finset.mem_univ z)
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

/-- The same codebook family works at all sinks. The channel for a
requested stream averages over all the other independently sampled streams. -/
theorem simultaneous [DecidableEq I] [DecidableEq Y] (a : Z → I) (f : Z → (I → X) → Y) {r ε : ℝ} (hr : 0 ≤ r)
    (ht : 0 < t) (h : ∀ z, t*r < info (fun u : I → X => u (a z)) (f z)) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∃ (C : I → Book X (size s r) (s/t))
      (d : Z → (Fin (s/t) → Y) → Fin (size s r)),
      avg (fun m => if ∃ z, d z (fun j => f z (stream C m j)) ≠ m (a z)
        then (1:ℝ) else 0) ≤ ε := by
  let δ := ε / (Fintype.card Z : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hh (z : Z) := ensemble (channel (a z) (f z)) hr ht (by rw [channel_info];exact h z) hδ
  filter_upwards [eventually_all.mpr hh] with s hs
  choose d hd using hs
  let G := fun (C : I → Book X (size s r) (s/t)) (z : Z) =>
    avg (miss (a z) (f z) (d z) C)
  obtain ⟨C,hC⟩ := choose_book (fun C => ∑ z, G C z)
  rw [avg_sum] at hC
  have hsum : ∑ z, G C z ≤ ε := by
    refine hC.trans (le_trans (Finset.sum_le_sum (g := fun _ => δ) ?_) ?_)
    · intro z _
      unfold G
      rw [expected]
      exact hd z
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,δ]
    exact (mul_div_cancel₀ ε (by positivity : (Fintype.card Z : ℝ) ≠ 0)).le
  refine ⟨C,fun z => d z (C (a z)),?_⟩
  unfold G at hsum
  rw [← avg_sum (fun m z => miss (a z) (f z) (d z) C m)] at hsum
  refine (avg_mono ?_).trans hsum
  intro m
  exact union_le (fun z => d z (C (a z)) (fun j => f z (stream C m j)) ≠ m (a z))

open Lean in
run_cmd do
  for n in #[``choose_book, ``union_le, ``simultaneous] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Cert
end
