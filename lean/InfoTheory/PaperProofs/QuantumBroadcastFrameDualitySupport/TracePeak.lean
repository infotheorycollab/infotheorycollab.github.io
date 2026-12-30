import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.WordScore
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.BasisWitness

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ.Bases
open Set Matrix Spectral
open scoped ComplexOrder Classical Matrix ComplexConjugate
variable {I : Type} {d : ℕ} [Fintype I] [Nonempty I] [NeZero d]
variable (a : Bases I d)

lemma trace_cross (i j : I) (x y : Fin d) :
    ((a.state i x).mat * (a.state j y).mat).trace =
      conj (((a.A i)ᴴ * a.A j) x y) * (((a.A i)ᴴ * a.A j) x y) := by
  change (vecMulVec (a.vec i x) (star (a.vec i x)) *
    vecMulVec (a.vec j y) (star (a.vec j y))).trace = _
  rw [vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul]
  simp [vec,Matrix.mul_apply,dotProduct,mul_comm]

def Coherent (μ : ℝ) := ∀ i j, i ≠ j → ∀ x y,
  (conj (((a.A i)ᴴ * a.A j) x y) * (((a.A i)ᴴ * a.A j) x y)).re ≤ μ

lemma kernel {μ : ℝ} (h : a.Coherent μ) (u v : I) (x y : Fin d) :
    ((a.channel.state (u,x)).mat * (a.channel.state (v,y)).mat).trace.re ≤
      if u=v then 1 else μ := by
  unfold channel
  rw [a.trace_cross]
  by_cases huv : u=v
  · subst v
    rw [a.cols]
    by_cases hxy : x=y <;> simp [hxy,Matrix.one_apply]
  rw [if_neg huv]
  exact h _ _ huv _ _

lemma coherence (h : a.MUB) : a.Coherent (1/d) := by
  intro i j hij x y
  rw [h i j hij x y]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re,one_div]

theorem renyi_two {Q : Type} [Fintype Q]
    {μ : ℝ} (h : a.Coherent μ)
    (B : I → Fin d → Op Q) (hb : ∀ i v, (B i v).PosSemidef) :
    Renyi.purity (∑ i, ∑ v, Matrix.kronecker (B i v) (a.state i v).mat) ≤
      (1-μ)*(∑ i, Renyi.purity (∑ v, B i v)) + μ * Renyi.purity (∑ i, ∑ v, B i v) :=
  Renyi.renyi B (fun i v => (a.state i v).mat) hb (a.kernel h)

theorem capacity_overlap {μ : ℝ} (hμ : 0 ≤ μ) (h : a.Coherent μ)
    (c : CodingLaws a.channel) (b : Bounds)
    (hp : productLaw (X:=I × Fin d)) (ht : tagLaw (X:=I × Fin d)) :
    capacity a.channel ⊆ {r : Rate | r.1+r.2 ≤
      log2 d + log2 (1+((Fintype.card I:ℝ)-1)*μ)} := by
  intro r hr
  have hx : r.1+r.2 ≤ log2 d + regularized a.channel :=
    sum_capacity a.channel c ⟨c.entropy,hp,bounded_gaps c b⟩ ht (b.output a.channel) hr
  refine hx.trans (add_le_add le_rfl ?_)
  apply csSup_le (normalized_ne a.channel)
  rintro _ ⟨n,hn,rfl⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr (show 0 < n from hn)),mul_comm]
  exact block_overlap a.channel rfl hμ (a.kernel h) n

theorem capacity_mub (h : a.MUB)
    (c : CodingLaws a.channel) (b : Bounds)
    (hp : productLaw (X:=I × Fin d)) (ht : tagLaw (X:=I × Fin d)) :
    capacity a.channel ⊆ {r : Rate | r.1+r.2 ≤ log2 ((d:ℝ)+Fintype.card I-1)} := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hi : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α:=I)
  have hv : 0 < 1+((Fintype.card I:ℝ)-1)*(1/d) := by
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sub_nonneg.mpr hi) (by positivity))
  have he : (d:ℝ)+Fintype.card I-1 = d * (1+((Fintype.card I:ℝ)-1)*(1/d)) := by
    field_simp
    ring
  rw [he]
  simp only [InfoTheory.log2,Real.log_mul hd.ne' hv.ne',add_div]
  exact a.capacity_overlap (by positivity) (a.coherence h) c b hp ht

open Lean in
run_cmd do
  for n in #[``trace_cross,``coherence,``renyi_two,``capacity_overlap,``capacity_mub] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.CQ.Bases
end
