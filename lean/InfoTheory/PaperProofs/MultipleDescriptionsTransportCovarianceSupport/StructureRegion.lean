import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.StructureHull
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
open Real Set Filter Topology


variable {J T : Type} [Fintype J]
abbrev Point := Fin 5 → ℝ
abbrev Stats (J : Type) := (J ⊕ Fin 6) → ℝ

def cap (r : Point) (i : Fin 6) := if h : i.val < 5 then r ⟨i.val,h⟩ else r 0 + r 1

def Meets (p : J → ℝ) (r : Point) (v : Stats J) :=
  (∀ j, v (.inl j) = p j) ∧ ∀ i, v (.inr i) ≤ cap r i

def region (f : T → Stats J) (p : J → ℝ) : Set Point :=
  {r | ∃ v ∈ convexHull ℝ (range f), Meets p r v}

theorem finite_support {p : J → ℝ} {f : T → Stats J} {r : Point} (h : r ∈ region f p) :
    ∃ n ≤ Fintype.card J + 7, ∃ (w : Fin n → ℝ) (z : Fin n → T),
      w ∈ stdSimplex ℝ (Fin n) ∧ Meets p r (∑ i, w i • f (z i)) := by
  obtain ⟨v,hv,h⟩ := h
  obtain ⟨n,hn,w,z,hw,rfl⟩ := sparse hv
  exact ⟨n,by simpa [Nat.add_assoc] using hn,w,z,hw,h⟩

theorem convex_region (f : T → Stats J) (p : J → ℝ) : Convex ℝ (region f p) := by
  rintro x ⟨u,hu,eu,lu⟩ y ⟨v,hv,ev,lv⟩ a b ha hb he
  refine ⟨a • u + b • v,convex_convexHull ℝ _ hu hv ha hb he,?_,?_⟩
  · intro j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,eu,ev,← add_mul,he,one_mul]
  · intro i
    have e : cap (a • x + b • y) i = a*cap x i + b*cap y i := by
      unfold cap
      split <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left (lu i) ha) (mul_le_mul_of_nonneg_left (lv i) hb)

theorem closed_region [TopologicalSpace T] [CompactSpace T] {f : T → Stats J}
    (hf : Continuous f) (p : J → ℝ) : IsClosed (region f p) := by
  let S := convexHull ℝ (range f)
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp (compact_hull hf)
  let A := {z : Point × S | Meets p z.1 z.2.val}
  have e : region f p = Prod.fst '' A := by
    ext r
    constructor
    · rintro ⟨v,hv,h⟩
      exact ⟨(r,⟨v,hv⟩),h,rfl⟩
    · rintro ⟨⟨r,v⟩,h,rfl⟩
      exact ⟨v.val,v.property,h⟩
  rw [e]
  apply isClosedMap_fst_of_compactSpace
  unfold A Meets
  simp only [setOf_and,setOf_forall]
  apply IsClosed.inter
  · apply isClosed_iInter;intro j
    have hh : Continuous (fun z : Point × S => z.2.val (Sum.inl j)) :=
      (continuous_apply (Sum.inl j : J ⊕ Fin 6)).comp (continuous_subtype_val.comp continuous_snd)
    exact isClosed_eq hh continuous_const
  · apply isClosed_iInter
    intro i
    have hh : Continuous (fun z : Point × S => z.2.val (Sum.inr i)) :=
      (continuous_apply (Sum.inr i : J ⊕ Fin 6)).comp (continuous_subtype_val.comp continuous_snd)
    refine isClosed_le hh ?_
    unfold cap
    by_cases h : i.val < 5 <;> simp only [h,↓reduceDIte] <;> fun_prop

open Lean in
run_cmd do
  for n in #[``finite_support, ``convex_region, ``closed_region] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Structure
end
