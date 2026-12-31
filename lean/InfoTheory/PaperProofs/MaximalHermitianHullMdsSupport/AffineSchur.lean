module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Failure
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Grs
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
open Finset Polynomial Module
variable {F I : Type*} [Field F] {α β u v : I → F} {a c : ℕ}

theorem schur_expr (hc : 2 ≤ c) (π : Equiv.Perm I) {w : I → F}
    (hw : w ∈ schur (grs (some ∘ α) u 1) (grs (some ∘ β) v (c-1)) π) :
    ∃ P Q : F[X], P.natDegree < c ∧ Q.natDegree < c ∧
      ∀ i, w i = u (π i)*v i*(P.eval (β i) - α (π i)*Q.eval (β i)) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x,hx,y,hy,rfl⟩ := hw
    obtain ⟨f,hf,he⟩ := mem_grs.mp hx
    obtain ⟨g,hg,he'⟩ := mem_grs.mp hy
    obtain ⟨a,b,rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hf
    refine ⟨C b*g,C (-a)*g,natDegree_C_mul_le _ _ |>.trans_lt (by omega),
      natDegree_C_mul_le _ _ |>.trans_lt (by omega),?_⟩
    intro i
    dsimp only
    rw [← he,← he']
    simp [point]
    ring
  | zero => exact ⟨0,0,by simp;omega,by simp;omega,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P,Q,hp,hq,e⟩ := hx
    obtain ⟨P',Q',hp',hq',e'⟩ := hy
    refine ⟨P+P',Q+Q',natDegree_add_le _ _ |>.trans_lt (max_lt hp hp'),
      natDegree_add_le _ _ |>.trans_lt (max_lt hq hq'),?_⟩
    intro i
    rw [Pi.add_apply,e,e',eval_add,eval_add]
    ring
  | smul b x _ hx =>
    obtain ⟨P,Q,hp,hq,e⟩ := hx
    refine ⟨C b*P,C b*Q,natDegree_C_mul_le _ _ |>.trans_lt hp,
      natDegree_C_mul_le _ _ |>.trans_lt hq,?_⟩
    intro i
    rw [Pi.smul_apply,smul_eq_mul,e,eval_mul,eval_C,eval_mul,eval_C]
    ring

variable [Fintype F] [Fintype I]

theorem affine_collapse (ha : Function.Injective α) (hb : Function.Injective β)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hn : 2*c+1 ≤ Fintype.card I) (hc : 2 ≤ c) (hf : failure (Fintype.card I) c < 1)
    (hq : Fintype.card I ≤ Fintype.card F) :
    best (grs (some ∘ α) u 1) (perp (grs (some ∘ β) v (c-1))) =
      finrank F (grs (some ∘ α) u 1) := by
  classical
  obtain ⟨π,hπ⟩ := good_perm ha hb hn hc hf
  let A := grs (some ∘ α) u 1
  let B := perp (grs (some ∘ β) v (c-1))
  have h : ∀ i, Pi.single i 1 ∉ schur A (perp B) π := by
    intro i hi
    unfold B at hi
    rw [dual_dual] at hi
    obtain ⟨P,Q,hp,hq,he⟩ := schur_expr hc π hi
    have hm : ∀ j, j ≠ i → P.eval (β j) = α (π j)*Q.eval (β j) := by
      intro j hj
      have hh := he j
      rw [Pi.single_eq_of_ne hj] at hh
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero (hu _) (hv _)))
    have he' := he i
    rw [Pi.single_eq_same,hπ i P Q hp hq hm,sub_self,mul_zero] at he'
    exact one_ne_zero he'
  obtain ⟨r,hr,hh⟩ := (has_weight _ hq).mpr h
  exact (ceiling A B).mpr ⟨π,r,hh,(schur_dual A B π r).mp hr⟩

def chart (r : F) : Option F → F
  | none => 0
  | some x => (x-r)⁻¹

def chartWeight (r : F) (a : ℕ) : Option F → F
  | none => 1
  | some x => (x-r)^a

theorem to_affine {α : I → Option F} (ha : Function.Injective α) (hv : ∀ i, v i ≠ 0)
    (hq : Fintype.card I ≤ Fintype.card F) (hn : a < Fintype.card I) :
    ∃ β w : I → F, Function.Injective β ∧ (∀ i, w i ≠ 0) ∧ grs α v a = grs (some ∘ β) w a := by
  classical
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.image α).card < (univ : Finset (Option F)).card by
      rw [card_image_of_injective _ ha,card_univ,card_univ,Fintype.card_option];omega)
  have hr : ∀ i, α i ≠ z := fun i e => hz (mem_image.mpr ⟨i,mem_univ _,e⟩)
  cases z with
  | none =>
    let β := fun i => (α i).getD 0
    have he : some ∘ β = α := by
      ext i
      have hi := hr i
      cases h : α i <;> simp_all [β]
    exact ⟨β,v,Function.Injective.of_comp (he.symm ▸ ha : Function.Injective (some ∘ β)),hv,by rw [he]⟩
  | some r =>
    let β := chart r ∘ α
    let w := fun i => v i * chartWeight r a (α i)
    have hb : Function.Injective β := by
      intro i j h
      apply ha
      have hi := hr i
      have hj := hr j
      unfold β at h
      cases ei : α i <;> cases ej : α j <;>
        simp_all [chart,sub_eq_zero,sub_left_inj]
      exact hj (sub_eq_zero.mp h.symm)
    have hw : ∀ i, w i ≠ 0 := by
      intro i
      apply mul_ne_zero (hv i)
      have hi := hr i
      cases e : α i <;> simp_all [chartWeight,sub_eq_zero]
    refine ⟨β,w,hb,hw,Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
    · intro x hx
      obtain ⟨f,hf,he⟩ := mem_grs.mp hx
      refine mem_grs.mpr ⟨changePoint r a f,changePoint_deg _ hf,?_⟩
      intro i
      rw [← he]
      change v i * chartWeight r a (α i) * (changePoint r a f).eval (chart r (α i)) = _
      have hi := hr i
      cases e : α i with
      | none => simp [chartWeight,point,chart,changePoint_zero _ hf]
      | some y =>
        rw [e] at hi
        have h := changePoint_eval r hf (inv_ne_zero (sub_ne_zero.mpr (fun h => hi (congrArg some h))))
        rw [inv_inv,sub_add_cancel] at h
        rw [chartWeight,chart,mul_assoc,mul_comm ((y-r)^a),h]
        rfl
    · rw [grs_dim ha hv hn,grs_dim (Option.some_injective F |>.comp hb) hw hn]

end InfoTheory.PaperProofs.MaximalHermitianHullMds.Relative
