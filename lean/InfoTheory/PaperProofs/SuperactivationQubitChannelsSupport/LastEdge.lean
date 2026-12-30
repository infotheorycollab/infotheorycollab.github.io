import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Fresh
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {I J B E : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype E]
  [DecidableEq I] [DecidableEq J] [DecidableEq B] [DecidableEq E]
variable (M : Matrix I Bit ℂ) (b : I → B) (e : I → E)

lemma route_pure (h : Pure M) (hi : Function.Injective fun i => (b i,e i)) :
    Pure (route M b e) := h.apply (basisMap_iso hi)

lemma fresh_commute (k : Label) (x : B) (y : E) (a : Bit) :
    fresh (route M b e) ((x,y),k) a =
      ∑ i, if b i = x ∧ e i = y then fresh M (i,k) a else 0 := by
  simp only [fresh,Matrix.of_apply]
  rw [route,Matrix.mul_assoc]
  change (1/2:ℂ) * route (M * weyl k) b e (x,y) a = _
  rw [route_entry, Finset.mul_sum]
  simp only [mul_ite,mul_zero]

lemma lost_entry (k : Label) (x : B) (y : E) (a : Bit) :
    route (fresh M) (fun p => b p.1) (fun p => (e p.1,p.2)) (x,y,k) a =
      fresh (route M b e) ((x,y),k) a := by
  rw [route_entry,fresh_commute,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : b i = x <;> by_cases g : e i = y <;> simp [h,g]

lemma lost_coh (hp : Pure M) (hi : Function.Injective fun i => (b i,e i)) :
    coh (route (fresh M) (fun p => b p.1) (fun p => (e p.1,p.2))) = -S (mixed 2) := by
  have h : jointR (route (fresh M) (fun p => b p.1) (fun p => (e p.1,p.2))) =
      mixed 2 ⊗ₖ rhoB (route M b e) := by
    ext ⟨a,x⟩ ⟨d,z⟩
    simp only [jointR,Matrix.of_apply,Fintype.sum_prod_type,lost_entry]
    have he (y : E) := congrArg (fun T => T (a,x,y) (d,z,y)) (fresh_joint (route M b e))
    simp only [jointR,Matrix.of_apply,kronecker_apply,Fintype.sum_prod_type] at he
    simp only [he,rhoB,trR,kronecker_apply,Matrix.of_apply, Finset.mul_sum]
  rw [coh_jointR,h]
  exact conditional_product (mixed_state 2) (route_pure M b e hp hi).state.left

lemma won_coh (hp : Pure M) (hi : Function.Injective fun i => (b i,e i)) :
    coh (route (fresh M) (fun p => (b p.1,p.2)) (fun p => e p.1)) = S (mixed 2) := by
  have he := lost_coh M e b hp (fun i j h => hi (congrArg Prod.swap h))
  rw [← route_flip,coh_flip] at he
  exact neg_injective he

def tagged (P : Matrix (B × E) Bit ℂ) (k : Label) :=
  (basisMap (fun x : B => (x,k)) ⊗ₖ basisMap (fun y : E => (y,k))) * (P * weyl k)

lemma tagged_entry (P : Matrix (B × E) Bit ℂ) (k j l : Label) (x : B) (y : E) (a : Bit) :
    tagged P k ((x,j),(y,l)) a =
      if k = j ∧ k = l then (P * weyl k) (x,y) a else 0 := by
  rw [tagged,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [basisMap,kronecker_apply,Matrix.of_apply,Prod.mk.injEq]
  by_cases h : k = j
  · subst j
    by_cases g : k = l
    · subst l
      simp [ite_mul,mul_ite]
    simp [g]
  simp [h]

lemma tagged_apart (P : Matrix (B × E) Bit ℂ) {j k : Label} (h : j ≠ k) :
    Apart (tagged P j) (tagged P k) := by
  rintro ⟨⟨x,l⟩,y,m⟩ ⟨⟨z,r⟩,w,s⟩ a d f g
  rw [tagged_entry] at f g
  split_ifs at f g <;> simp_all <;> grind

lemma tagged_coh (P : Matrix (B × E) Bit ℂ) (k : Label) : coh (tagged P k) = coh P := by
  have hz (Z : Type) : Function.Injective (fun x : Z => (x,k)) :=
    fun _ _ e => congrArg Prod.fst e
  rw [tagged,coh_local _ (basisMap_iso (hz B)) (basisMap_iso (hz E)),coh_reference _ (weyl_unit _)]

lemma cross_coh :
    coh (route (fresh M) (fun p => (b p.1,p.2)) (fun p => (e p.1,p.2))) =
      coh (route M b e) := by
  have h : route (fresh M) (fun p => (b p.1,p.2)) (fun p => (e p.1,p.2)) =
      (1/2:ℂ) • ∑ k, tagged (route M b e) k := by
    ext ⟨⟨x,j⟩,y,l⟩ a
    rw [route_entry,Fintype.sum_prod_type,Matrix.smul_apply,Matrix.sum_apply]
    simp only [tagged_entry,Prod.mk.injEq]
    by_cases z : j = l
    · subst l
      simp only [and_self,Finset.sum_ite_eq',Finset.mem_univ,ite_true,smul_eq_mul]
      change _ = fresh (route M b e) ((x,y),j) a
      rw [fresh_commute]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hx : b i = x <;> by_cases hy : e i = y <;> simp [hx,hy]
    have hz (k : Label) : ¬ (k = j ∧ k = l) := fun e => z (e.1.symm.trans e.2)
    simp [hz]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro k _
    split <;> grind
  rw [h,coh_scale,quarter_norm,coh_sum _ (fun _ _ => tagged_apart _)]
  simp_rw [tagged_coh]
  simp [Label,Key]
  <;> ring


open Lean in
run_cmd do
  for n in #[``route_pure, ``fresh_commute, ``lost_entry, ``lost_coh, ``won_coh, ``tagged, ``tagged_entry, ``tagged_apart, ``tagged_coh, ``cross_coh] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
