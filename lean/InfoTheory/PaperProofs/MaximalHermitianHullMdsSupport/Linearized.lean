module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Trace

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q b c : ℕ}

namespace Space
variable {V : Finset F} (h : Space q b V)
include h

omit [Fintype F] [DecidableEq F] in
theorem plus {x y : F} (hx : x ∈ V) (hy : y ∈ V) : x+y ∈ V := by
  simpa using h.sub x hx _ (h.sub _ h.zero _ hy)

omit [Fintype F] [DecidableEq F] in
theorem translate {x : F} (hx : x ∈ V) (y : F) :
    (Lagrange.nodal V id).eval (x+y) = (Lagrange.nodal V id).eval y := by
  rw [Lagrange.eval_nodal,Lagrange.eval_nodal]
  apply prod_bij (fun v _ => v-x)
  · exact fun _ hv => h.sub _ hv _ hx
  · intro a _ b _ he
    exact sub_left_inj.mp he
  · intro v hv
    exact ⟨v+x,h.plus hv hx,add_sub_cancel_right _ _⟩
  · intro v _
    simp only [id_eq]
    ring

omit [Fintype F] [DecidableEq F] in
theorem additive (x y : F) :
    (Lagrange.nodal V id).eval (x+y) =
      (Lagrange.nodal V id).eval x + (Lagrange.nodal V id).eval y := by
  let L := Lagrange.nodal V id
  have hp := card_pos.mpr (show V.Nonempty from ⟨0,h.zero⟩)
  have hm : IsMonicOfDegree L V.card := ⟨Lagrange.natDegree_nodal,Lagrange.nodal_monic⟩
  have hn : IsMonicOfDegree (L.comp (X+C y)) V.card := by
    refine ⟨?_,hm.monic.comp_X_add_C y⟩
    rw [natDegree_comp,hm.natDegree_eq,natDegree_X_add_C,Nat.mul_one]
  have he : L.comp (X+C y) - L = C (L.eval y) := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ V _ (max_lt
      (IsMonicOfDegree.natDegree_sub_lt hp.ne' hn hm) (by rw [natDegree_C];exact hp))
    intro z hz
    rw [eval_sub,eval_comp,eval_add,eval_X,eval_C,eval_C]
    have hh : L.eval z = 0 := Lagrange.eval_nodal_at_node (v := id) hz
    rw [hh,sub_zero]
    exact h.translate hz y
  have hh := congrArg (eval x) he
  rw [eval_sub,eval_comp,eval_add,eval_X,eval_C,eval_C] at hh
  exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)

omit [Fintype F] [DecidableEq F] in
theorem compatibility (σ : F →+* F) (hp : ∀ x, σ x = x^q) (x : F) :
    (Lagrange.nodal V id).eval (x+x^q) =
      (Lagrange.nodal V id).eval x + ((Lagrange.nodal V id).eval x)^q := by
  rw [h.additive]
  congr 1
  rw [Lagrange.eval_nodal,Lagrange.eval_nodal,← hp, ← hp,map_prod]
  apply prod_congr rfl
  intro v hv
  rw [map_sub, hp (id v),id_eq,h.fixed v hv]

theorem image_le (hq : 1 < q) (hc : Fintype.card F = q*q)
    (σ : F →+* F) (hp : ∀ x, σ x = x^q) (he : c*b = q) :
    ((fixedSet F q).image (fun x => (Lagrange.nodal V id).eval x)).card ≤ c := by
  let L := Lagrange.nodal V id
  let W := (fixedSet F q).image fun x => L.eval x
  have hs : ∀ y ∈ W, b ≤ ((fixedSet F q).filter fun x => L.eval x = y).card := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [← h.size]
    apply card_le_card_of_injOn (fun v => v+x)
    · intro v hv
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,h.translate hv x⟩
      change (v+x)^q = v+x
      rw [← hp,map_add,hp,hp,h.fixed v hv,(mem_filter.mp hx).2]
    · exact fun _ _ _ _ e => add_right_cancel e
  have hm : Set.MapsTo (fun x => L.eval x) ↑(fixedSet F q) ↑W :=
    fun _ hx => mem_image_of_mem _ hx
  have hh := sum_le_sum hs
  rw [sum_const, smul_eq_mul,← card_eq_sum_card_fiberwise hm,fixed_card hq hc σ hp,← he] at hh
  have hb : 0 < b := h.size ▸ card_pos.mpr ⟨0,h.zero⟩
  exact Nat.le_of_mul_le_mul_right hh hb

theorem indicator_poly (hq : 1 < q) (hc : Fintype.card F = q*q)
    (σ : F →+* F) (hp : ∀ x, σ x = x^q) (he : c*b = q) :
    ∃ L Q : F[X], L.natDegree = b ∧ Q.natDegree < c ∧
      ∀ x, Q.eval (L.eval x + (L.eval x)^q) = if x ∈ trSet q V then 1 else 0 := by
  let L := Lagrange.nodal V id
  let W := (fixedSet F q).image fun x => L.eval x
  have hs : W.card ≤ c := h.image_le hq hc σ hp he
  have h0 : (0:F) ∈ W := mem_image.mpr ⟨0,
    by simp [fixedSet,zero_pow (by omega : q ≠ 0)],Lagrange.eval_nodal_at_node (v := id) h.zero⟩
  let R := Lagrange.nodal (W.erase 0) id
  have hn : R.eval 0 ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun _ hv => Ne.symm (mem_erase.mp hv).1
  refine ⟨L,(R.eval 0)⁻¹ • R, Lagrange.natDegree_nodal.trans h.size, ?_,?_⟩
  · apply (natDegree_smul_le _ _).trans_lt
    unfold R
    rw [Lagrange.natDegree_nodal, card_erase_of_mem h0]
    have := card_pos.mpr (show W.Nonempty from ⟨_,h0⟩)
    omega
  intro x
  rw [eval_smul,smul_eq_mul, ← h.compatibility σ hp]
  simp only [trSet,mem_filter,mem_univ,true_and]
  split
  · rename_i hx
    have hz : (Lagrange.nodal V id).eval (x+x^q) = 0 :=
      Lagrange.eval_nodal_at_node (v := id) hx
    rw [hz,inv_mul_cancel₀ hn]
  · rename_i hx
    have hv : L.eval (x+x^q) ≠ 0 :=
      Lagrange.eval_nodal_not_at_node fun v hv e => hx (by change x+x^q = v at e; rwa [e])
    have hy : L.eval (x+x^q) ∈ W := mem_image_of_mem _
      (mem_filter.mpr ⟨mem_univ _,tr_fixed hc σ hp x⟩)
    have hz : R.eval (L.eval (x+x^q)) = 0 :=
      Lagrange.eval_nodal_at_node (v := id) (mem_erase.mpr ⟨hv,hy⟩)
    exact mul_eq_zero_of_right _ hz

end Space
end InfoTheory.PaperProofs.MaximalHermitianHullMds
