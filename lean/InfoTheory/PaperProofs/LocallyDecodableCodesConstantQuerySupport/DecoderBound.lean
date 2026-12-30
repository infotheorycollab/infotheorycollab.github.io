import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Comparison

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

def Guarantees (C : Code k n) (D : RandAdaptiveDecoder k n q) (i : Fin k) (δ p : ℝ) :=
  ∀ x y, (hammingDist y (C x) : ℝ) ≤ δ*n → p ≤ D.successProb i y (x i)

lemma good_iff (C : Code k n) (D : RandAdaptiveDecoder k n q) (i : Fin k)
    {δ s : ℝ} (hδ : 0 ≤ δ) : i ∈ good C D δ s ↔ ∃ p, s < p ∧ Guarantees C D i δ p := by
  constructor
  · intro hi
    let S := univ.filter (fun z : Word k × Word n => (hammingDist z.2 (C z.1):ℝ) ≤ δ*n)
    have hn : S.Nonempty := by
      refine ⟨(fun _ => false, C (fun _ => false)),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      simp only [hammingDist_self,Nat.cast_zero]
      positivity
    obtain ⟨⟨x,y⟩,hm,hmin⟩ := S.exists_min_image (fun z => D.successProb i z.2 (z.1 i)) hn
    exact ⟨_, (mem_filter.mp hi).2 x y (mem_filter.mp hm).2,
      fun a b h => hmin (a,b) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  · rintro ⟨p,hp,h⟩
    exact mem_filter.mpr ⟨mem_univ _,fun x y hy => hp.trans_le (h x y hy)⟩

def reply (D : RandAdaptiveDecoder k n q) (i : Fin k) (y : Word n) :=
  ∑ ω, D.weight i ω * treeSign (D.tree i ω) y

lemma successReply (D : RandAdaptiveDecoder k n q) (i : Fin k) (y : Word n) (b : Bool) :
    D.successProb i y b = (1 + bitSign b * reply D i y)/2 := by
  rw [D.successProb_eq_bitSign,reply,mul_sum]
  simp only [treeSign, mul_left_comm (bitSign b)]

lemma decoderBound (D : RandAdaptiveDecoder k n q) (i : Fin k)
    (P Q : Law (Word n)) {θ : ℝ}
    (h : ∀ t : DecisionTree n, t.depth ≤ q → |(LinearTest.diff P Q).run (treeSign t)| ≤ θ) :
    (P.avg (reply D i) - Q.avg (reply D i))/2 ≤ θ := by
  have he (L : Law (Word n)) : L.avg (reply D i) =
      ∑ ω, D.weight i ω * L.avg (treeSign (D.tree i ω)) := by
    change L.avg (fun y => ∑ ω, D.weight i ω * treeSign (D.tree i ω) y) = _
    rw [L.sum]
    apply sum_congr rfl
    intro ω _
    exact L.scale _ _
  rw [he,he,← sum_sub_distrib, sum_div]
  calc
    _ ≤ ∑ ω, D.weight i ω * θ := by
      apply sum_le_sum
      intro ω _
      rw [← mul_sub,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (abs_le.mp (h _ (D.depth_le i ω))).2
        (D.weight_nonneg i ω)
    _ = θ := by rw [← sum_mul,D.weight_sum,one_mul]

theorem errorBound (D : RandAdaptiveDecoder k n q) (i : Fin k)
    (P Q : Law (Word n)) {θ p e : ℝ}
    (hp : p - e ≤ P.avg (fun y => D.successProb i y false))
    (hq : p - e ≤ Q.avg (fun y => D.successProb i y true))
    (h : ∀ t : DecisionTree n, t.depth ≤ q → |(LinearTest.diff P Q).run (treeSign t)| ≤ θ) :
    2*p-1 ≤ θ + 2*e := by
  simp only [successReply,Law.div,Law.add,Law.const,Law.scale,bitSign_false,
    bitSign_true] at hp hq
  linarith [decoderBound D i P Q h]

open Lean in
run_cmd do
  for nm in #[``good_iff, ``successReply, ``decoderBound, ``errorBound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
