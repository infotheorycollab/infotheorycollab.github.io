import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Reduction
import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Dual

namespace InfoTheory.PaperProofs.BatchCodesMultisetRedundancy
noncomputable section
open Finset
variable {X D B : Type*} [DecidableEq X] [DecidableEq D] [DecidableEq B]
    [Fintype X] [Fintype B] (f : D → X → B)

def planarMap : (X → Bit) →ₗ[Bit] (Coord X D B → Bit) where
  toFun := encode f
  map_add' := by
    intro z w
    ext (x|l|u)
    · rfl
    · simp only [Pi.add_apply,encode,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split <;> simp
    · simp [encode,sum_add_distrib]
  map_smul' := by
    intro c z
    ext (x|l|u)
    · rfl
    · simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, encode,mul_sum]
      apply sum_congr rfl
      intro i _
      split <;> simp
    · simp [encode,mul_sum]

omit [DecidableEq X] [DecidableEq D] [DecidableEq B] [Fintype X] in
theorem planarSize [Fintype D] (h : Fintype.card D = 5) :
    Fintype.card (B × B) = Fintype.card B ^ 2 ∧
    Fintype.card (Coord (B × B) D B) = Fintype.card B ^ 2 + (5 * Fintype.card B + 1) := by
  simp [Coord,h,pow_two]

/-- A correction on unused lines satisfying the two unit equations and
the zero equations on the other data positions gives six local decoders.
The dual test in fredholm33 applies with these rows and the unused columns. -/
theorem system33 [Fintype D] (plane : Triangle.Plane f) {P Q : X} (pq : P ≠ Q)
    {a b c : D} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : f a P ≠ f a Q) (hb : f b P ≠ f b Q) (hc : f c P ≠ f c Q)
    (T : Finset D) (hT : Even T.card) (at' : a ∈ T) (bt : b ∈ T) (ct : c ∈ T) :
    ∃ Vb Vc, (f a Vb = f a Q ∧ f b Vb = f b P) ∧
      (f a Vc = f a Q ∧ f c Vc = f c P) ∧
      let L := triLines f a b c P Q Vb Vc
      ∀ E : Finset (D × B), Disjoint (univ.biUnion L) E →
      cov f E P = 1 → cov f E Q = 1 →
      (∀ x, Used f L (base P Q) x → x ≠ P → x ≠ Q → cov f E x = 0) →
      CanRead f (copies P 3 + copies Q 3) := by
  obtain ⟨Vb,Vc,hb',hc',lines,sep⟩ := trianglePack f plane ab ac bc ha hb hc
  refine ⟨Vb,Vc,hb',hc',?_⟩
  intro L E free p q hz
  have fit : Fits T L := by
    intro l hl
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hl
    fin_cases i <;> simp [L,triLines] at hi <;> simp [mem_product] <;> grind
  have ok := (finishTriangle f pq T hT at' bt ct E L
    (show L = triLines f a b c P Q Vb Vc from rfl) lines sep free).2.mpr ⟨p,q,hz⟩
  exact sound f (serves33 f T E fit free lines sep ok)

end
end InfoTheory.PaperProofs.BatchCodesMultisetRedundancy
