import Mathlib.Analysis.Convex.StdSimplex
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Measured

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace Measured
open Increment
variable {U D : Type} [Fintype U] [Fintype D]

/-- In each eigenbasis the row is the squared coordinate profile of a unit vector.
F is the homogeneous entropy difference in nats. The inputs isolate the
spectral facts needed by the optimization argument. -/
structure Spectral (U D : Type) [Fintype U] [Fintype D] where
  M : (U → ℝ) → U → D → ℝ
  F : (U → ℝ) → ℝ
  nonneg : ∀ p u i, 0 ≤ M p u i
  total : ∀ p u, ∑ i, M p u i = 1
  exact_gain : ∀ p, (∀ u, 0 ≤ p u) → gain (M p) p = F p
  measured : ∀ p q, (∀ u, 0 ≤ p u) → (∀ u, 0 ≤ q u) → gain (M p) q ≤ F q
  cont : ContinuousOn F (stdSimplex ℝ U)
  homogeneous : ∀ p, (∀ u, 0 ≤ p u) → ∀ t : ℝ, 0 ≤ t → F (t • p) = t * F p
  blocks : ∀ p q r, (∀ u, 0 ≤ p u) → (∀ u, 0 ≤ q u) → (∀ u, 0 ≤ r u) →
    (∀ u v, 0 < q u → 0 < r v → ∀ i, 0 < M p u i → M p v i = 0) →
    F (q+r) = F q + F r

def laws (s : Finset U) := {p : U → ℝ | face s p ∧ ∑ u, p u = 1}

lemma compact (s : Finset U) : IsCompact (laws s) := by
  have e : laws s = stdSimplex ℝ U ∩
      ⋂ u : U, ⋂ (_ : u ∉ s), {p : U → ℝ | p u = 0} := by
    ext p
    simp only [laws,face,mem_setOf_eq,mem_inter_iff,mem_iInter,stdSimplex]
    tauto
  rw [e]
  exact (isCompact_stdSimplex ℝ _).inter_right
    (isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply u) continuous_const)

lemma exists_law {s : Finset U} (hs : s.Nonempty) : (laws s).Nonempty := by
  obtain ⟨a,ha⟩ := hs
  refine ⟨fun u => if a=u then 1 else 0,⟨fun u => by dsimp only; split <;> norm_num,?_⟩,by simp⟩
  intro u hu
  exact if_neg (by rintro rfl; exact hu ha)

lemma face.scale {p : U → ℝ} {s : Finset U} (h : face s p) {t : ℝ} (ht : 0 ≤ t) :
    face s (t • p) :=
  ⟨fun _ => mul_nonneg ht (h.1 _),fun u hu => by simp [h.2 u hu]⟩

lemma normal {p : U → ℝ} {s : Finset U} (h : face s p)
    (ht : 0 < ∑ u, p u) : ((∑ u, p u)⁻¹ • p) ∈ laws s :=
  ⟨h.scale (inv_nonneg.mpr ht.le),by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,inv_mul_cancel₀ ht.ne']⟩

variable (A : Spectral U D)

lemma optimum {s : Finset U} (hs : s.Nonempty) :
    ∃ p ∈ laws s, ∀ q, face s q → A.F q ≤ (∑ u, q u) * A.F p := by
  obtain ⟨p,hp,hm⟩ := (compact s).exists_isMaxOn (exists_law hs)
    (A.cont.mono fun _ h => ⟨h.1.1,h.2⟩)
  refine ⟨p,hp,fun q hq => ?_⟩
  rcases (Finset.sum_nonneg (s:=Finset.univ) fun u _ => hq.1 u).eq_or_lt with e|ht
  · have hz : q = 0 := by
      funext u
      exact le_antisymm ((Finset.single_le_sum (f:=q) (fun u _ => hq.1 u)
        (Finset.mem_univ u)).trans e.ge) (hq.1 _)
    have he := A.homogeneous q hq.1 0 le_rfl
    simp only [zero_smul,zero_mul] at he
    simp [hz,he]
  have hu : A.F ((∑ u, q u)⁻¹ • q) ≤ A.F p := hm (normal hq ht)
  rw [A.homogeneous q hq.1 _ (inv_nonneg.mpr ht.le),inv_mul_le_iff₀ ht] at hu
  exact hu

lemma missing {s : Finset U} {p : U → ℝ} (hp : p ∈ laws s)
    (h : ∀ q, face s q → A.F q ≤ (∑ u, q u) * A.F p)
    {u : U} (hu : u ∈ s) (hz : p u = 0) (v : U) (hv : 0 < p v)
    (i : D) (hi : 0 < A.M p v i) : A.M p u i = 0 := by
  let c : U → ℝ := fun _ => A.F p
  have hm (q) (hq : face s q) :
      gain (A.M p) q - cost q c ≤ gain (A.M p) p - cost p c := by
    simp only [cost,c,← Finset.sum_mul,hp.2,one_mul,A.exact_gain p hp.1.1]
    linarith only [A.measured p q hp.1.1 hq.1,h q hq]
  have e := (stationarity hp.1 (A.nonneg p) (A.total p) hm hu).2 hz i
  rcases (A.nonneg p u i).eq_or_lt with g|g
  · exact g.symm
  exact False.elim (((mul_pos hv hi).trans_le
    (positive hp.1.1 (A.nonneg p) v i)).ne' (e g))

end Measured

open Lean in
run_cmd do
  for n in #[``Measured.optimum, ``Measured.missing] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
