module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.ZeroLemma
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Code
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.GroupTheory.Sylow

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q t m b c : ℕ}

theorem norm_preimage (hq : 1 < q) (hc : Fintype.card F = q*q)
    (σ : F →+* F) (hp : ∀ x, σ x = x^q) (y : F) (hy : y^q = y) :
    ∃ x, x^(q+1) = y := by
  let P := (X^(q+1)-C y : F[X])
  have hd : P.natDegree = q+1 := natDegree_X_pow_sub_C _
  have he : ∀ x, (P.eval x)^q = P.eval x := by
    intro x
    simp only [P,eval_sub,eval_pow,eval_X,eval_C]
    rw [← hp,map_sub,hp,hp,norm_fixed hc,hy]
  have hh := degree_succ_roots hq hc σ hp he hd
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (fiber P 0).card by omega)
  refine ⟨x,?_⟩
  have := (mem_filter.mp hx).2
  simpa [P,sub_eq_zero] using this

def trSet (q : ℕ) (V : Finset F) := univ.filter fun x : F => x+x^q ∈ V

omit [DecidableEq F] in
theorem tr_fixed (hc : Fintype.card F = q*q)
    (σ : F →+* F) (hp : ∀ x, σ x = x^q) (x : F) : (x+x^q)^q = x+x^q := by
  rw [← hp,map_add,hp,hp,← pow_mul,← hc,FiniteField.pow_card,add_comm]

theorem tr_count (hq : 1 < q) (hc : Fintype.card F = q*q)
    (σ : F →+* F) (hp : ∀ x, σ x = x^q) (V : Finset F) (hv : ∀ y ∈ V, y^q = y) :
    (trSet q V).card = V.card*q := by
  have hx : ∀ y ∈ V, ((trSet q V).filter fun x => x+x^q = y).card = q := by
    intro y hy
    let P := (X+X^q-C y : F[X])
    have hd : P.natDegree = q := by
      have hh : (X+X^q : F[X]).natDegree = q := by
        rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_X,natDegree_X_pow]; exact hq),natDegree_X_pow]
      unfold P
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hh,natDegree_C];omega),hh]
    have he : ∀ x, (P.eval x)^q = P.eval x := by
      intro x
      simp only [P,eval_sub,eval_add,eval_pow,eval_X,eval_C]
      rw [← hp,map_sub,hp,hp,tr_fixed hc σ hp,hv y hy]
    have heq : (trSet q V).filter (fun x => x+x^q = y) = fiber P 0 := by
      ext x
      simp [trSet,fiber,P,sub_eq_zero]
      exact fun h => h.symm ▸ hy
    rw [heq,degree_q_roots hq hc he hd]
  have hm : Set.MapsTo (fun x : F => x+x^q) (↑(trSet q V)) ↑V :=
    fun x hx => by exact (mem_filter.mp (show x ∈ trSet q V from hx)).2
  rw [card_eq_sum_card_fiberwise hm, sum_congr rfl hx, sum_const,smul_eq_mul]

theorem fixed_card (hq : 1 < q) (hc : Fintype.card F = q*q)
    (σ : F →+* F) (hp : ∀ x, σ x = x^q) : (fixedSet F q).card = q := by
  have he := tr_count hq hc σ hp (fixedSet F q) (fun _ h => (mem_filter.mp h).2)
  have hm : trSet q (fixedSet F q) = univ := by ext x; simp [trSet,fixedSet,tr_fixed hc σ hp]
  rw [hm,card_univ,hc] at he
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) he.symm

structure Space (q b : ℕ) (V : Finset F) : Prop where
  zero : (0:F) ∈ V
  sub : ∀ x ∈ V, ∀ y ∈ V, x-y ∈ V
  fixed : ∀ x ∈ V, x^q = x
  size : V.card = b

theorem space_exists {p r j : ℕ} [Fact p.Prime] [CharP F p]
    (hc : Fintype.card F = p^r*p^r) (hq : 1 < p^r) (hj : j ≤ r) :
    ∃ V : Finset F, Space (p^r) (p^(r-j)) V := by
  classical
  let σ : F →+* F := iterateFrobenius F p r
  have hp : ∀ x, σ x = x^(p^r) := fun _ => rfl
  let H : AddSubgroup F := {
    carrier := {x | σ x = x}
    zero_mem' := map_zero _
    add_mem' := by intro x y hx hy; exact (map_add σ x y).trans (congrArg₂ (·+·) hx hy)
    neg_mem' := by intro x hx; exact (map_neg σ x).trans (congrArg Neg.neg hx) }
  have hh : Nat.card (Multiplicative H) = p^r := by
    have hH : (univ : Finset H).image (fun x : H => (x:F)) = fixedSet F (p^r) := by
      ext x
      simp [H,fixedSet,hp]
    change Nat.card H = _
    have h := fixed_card hq hc σ hp
    rw [← hH,card_image_of_injective _ Subtype.val_injective,card_univ] at h
    rw [Nat.card_eq_fintype_card,h]
  obtain ⟨K,hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := Multiplicative H) p
    (show p^(r-j) ∣ Nat.card (Multiplicative H) by rw [hh];exact pow_dvd_pow p (by omega))
  let V := (univ : Finset K).image (fun z => ((z.val.toAdd : H) : F))
  refine ⟨V,⟨mem_image.mpr ⟨1,mem_univ _,rfl⟩,?_,?_,?_⟩⟩
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨i/j,mem_univ _,rfl⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact i.val.toAdd.property
  · unfold V
    have hi : Function.Injective (fun z : K => ((z.val.toAdd : H) : F)) := fun _ _ e => Subtype.ext (Multiplicative.toAdd.injective (Subtype.ext e))
    rw [card_image_of_injective _ hi,card_univ, ← Nat.card_eq_fintype_card]
    exact hK

end InfoTheory.PaperProofs.MaximalHermitianHullMds
