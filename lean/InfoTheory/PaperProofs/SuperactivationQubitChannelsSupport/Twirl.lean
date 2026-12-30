import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Labels
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Decouple
import Mathlib.Tactic.FieldSimp
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {X B E : Type} [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq X] [DecidableEq B] [DecidableEq E] {d n : ℕ} [NeZero n]
  (N : Chan X B E) (M : Matrix (X × Twin d) (Fin n) ℂ)

def Symmetric (M : Matrix (X × Twin d) (Fin n) ℂ) :=
  ∀ x i j a, M (x,i,j) a = M (x,j,i) a

def twisted (M : Matrix (X × Twin d) (Fin n) ℂ) :=
  (n:ℂ)⁻¹ • ∑ k : Key n, ((1 : Op X) ⊗ₖ basisMap (pack (d:=d) k)) * (M * weyl k)

def part (t : Key n × Bool) := post N (component t.1 t.2 d) (M * weyl t.1)

lemma twist_decomp :
    post N (split (Slots n d)).V (twisted M) =
    ((n:ℂ)⁻¹ * halfAmp) • ∑ t, part N M t := by
  unfold twisted post
  rw [Matrix.mul_smul,Matrix.mul_sum,mul_smul,Fintype.sum_prod_type (part N M)]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_bool,add_comm]
  exact (post_pre N (M * weyl k) (basisMap (pack k)) (split _).V).trans (by
    rw [split_pack,post_scale,post_add]; rfl)

lemma reversed_same (h : Symmetric M) :
    ((1 : Op X) ⊗ₖ reversedSide d) * M = M := by
  ext ⟨x,i,j⟩ a
  simp [Matrix.mul_apply, Fintype.sum_prod_type,reversedSide,basisMap,Matrix.one_apply,
    ite_mul,mul_ite,← Finset.ite_sum_zero]
  simp_rw [ite_and]
  simp [← Finset.ite_sum_zero]
  exact (h x i j a).symm

lemma part_coh (h : Symmetric M) (t : Key n × Bool) :
    coh (part N M t) = coh (post N (twinSide d) M) := by
  rw [part,component,coh_post_map _ _ _ (face_iso _ _ _) (face_iso _ _ _)]
  unfold post
  rw [← Matrix.mul_assoc,coh_reference _ (weyl_unit _)]
  split
  · have he : twinSide d * reversedSide d = reversedSide d := Matrix.one_mul _
    have hh := post_pre N M (reversedSide d) (twinSide d)
    rw [he,reversed_same M h] at hh
    exact congrArg coh hh.symm
  rfl

lemma part_apart (s t : Key n × Bool) (h : s ≠ t) : Apart (part N M s) (part N M t) := by
  intro i j a b u v
  obtain ⟨x,hx⟩ := post_support _ _ _ u
  obtain ⟨y,hy⟩ := post_support _ _ _ v
  obtain ⟨r,k⟩ := component_apart (k:=s.1) (s:=s.2) (l:=t.1) (t:=t.2) h d _ _ x y hx hy
  change i.1.2 ≠ j.1.2 at r
  change i.2.2 ≠ j.2.2 at k
  exact ⟨fun e => r (congrArg Prod.snd e),fun e => k (congrArg Prod.snd e)⟩

lemma twist_coh (h : Symmetric M) :
    coh (post N (split (Slots n d)).V (twisted M)) = coh (post N (twinSide d) M) := by
  rw [twist_decomp,coh_scale,coh_sum _ (part_apart N M),map_mul,half_norm]
  simp_rw [part_coh N M h]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp [Key,Complex.normSq_eq_norm_sq]
  field_simp


open Lean in
run_cmd do
  for n in #[``Symmetric, ``twisted, ``part, ``twist_decomp, ``reversed_same, ``part_coh, ``part_apart, ``twist_coh] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
