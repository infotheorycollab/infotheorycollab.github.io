module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Boolean
public import Mathlib.Data.Finset.SymmDiff

/-!
# Coordinate changes preserving binary degree

The controlled toggle adds a bit to a different coordinate. Taking the
empty controlling monomial instead translates by a coordinate vector.
-/

@[expose] public section
open Finset
open scoped symmDiff
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r : ℕ}

def flip (A : Cube m) (j : Fin m) (x : Cube m) : Cube m :=
  if A ⊆ x then x ∆ {j} else x

theorem mem_flip {A : Cube m} {j i : Fin m} {x : Cube m} :
    i ∈ flip A j x ↔ if i = j ∧ A ⊆ x then i ∉ x else i ∈ x := by
  by_cases ha : A ⊆ x <;> by_cases he : i = j <;>
    simp [flip,ha,he,mem_symmDiff]

theorem subset_flip {A J : Cube m} {j : Fin m} {x : Cube m} (hj : j ∉ J) :
    J ⊆ flip A j x ↔ J ⊆ x := by
  simp only [Finset.subset_iff, mem_flip]
  grind

theorem flip_flip (A : Cube m) (j : Fin m) (h : j ∉ A) (x : Cube m) :
    flip A j (flip A j x) = x := by
  ext i
  by_cases he : i = j <;> by_cases ha : A ⊆ x <;> simp [mem_flip, subset_flip h, he, ha]

def change (A : Cube m) (j : Fin m) (h : j ∉ A) : Equiv.Perm (Cube m) where
  toFun := flip A j
  invFun := flip A j
  left_inv := flip_flip A j h
  right_inv := flip_flip A j h

theorem degree_add {c d : Cube m → ZMod 2} (hc : Degree r c) (hd : Degree r d) :
    Degree r (fun x => c x + d x) := by
  intro J hj
  change (∑ x ∈ J.powerset, (c x + d x)) = _
  rw [sum_add_distrib, show (∑ x ∈ J.powerset, c x) = 0 from hc J hj, zero_add]
  exact hd J hj

theorem toggle_monomial (A : Cube m) (j : Fin m) {K : Cube m} (hj : j ∈ K)
    (x : Cube m) : mono K (flip A j x) =
      mono K x + mono ((K.erase j) ∪ A) x := by
  have sub (y : Cube m) : K ⊆ y ↔ j ∈ y ∧ K.erase j ⊆ y := by
    rw [← insert_subset_iff, insert_erase hj]
  unfold mono
  simp only [sub,union_subset_iff,subset_flip (notMem_erase _ _),mem_flip]
  by_cases h1 : A ⊆ x <;> by_cases h2 : K.erase j ⊆ x <;> by_cases h3 : j ∈ x <;>
    simp [h1,h2,h3,CharTwo.add_self_eq_zero]

theorem degree_flip {A : Cube m} (ha : A.card ≤ 1) (j : Fin m)
    {c : Cube m → ZMod 2} (hc : Degree r c) : Degree r (fun x => c (flip A j x)) := by
  obtain ⟨u,rfl⟩ := (degree_iff c).mp hc
  refine degree_sum univ (c := fun I x => u I * mono I.val (flip A j x)) fun I _ =>
    degree_smul ?_ _
  by_cases hj : j ∈ I.val
  · simp_rw [toggle_monomial A j hj]
    refine degree_add (degree_mono I.property) (degree_mono ((card_union_le _ _).trans ?_))
    rw [card_erase_of_mem hj]
    have hp := card_pos.mpr (show I.val.Nonempty from ⟨_,hj⟩)
    have hi := I.property
    omega
  · have he (x : Cube m) : mono I.val (flip A j x) = mono I.val x := by
      simp only [mono, subset_flip hj]
    simp_rw [he]
    exact degree_mono I.property

theorem bits_image (g : Equiv.Perm (Cube m)) (R : Finset (Cube m)) (x : Cube m) :
    bits (R.image g) x = bits R (g.symm x) := by
  have h : x ∈ R.image g ↔ g.symm x ∈ R := by
    constructor
    · intro he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      simpa using hy
    · intro hy
      exact mem_image.mpr ⟨_,hy,g.apply_symm_apply _⟩
  simp only [bits,h]

theorem preserve_coset {R V : Finset (Cube m)} (g : Equiv.Perm (Cube m))
    (hg : ∀ c, Degree r c → Degree r (fun x => c (g.symm x)))
    (h : Degree r (fun x => bits R x + bits V x)) :
    Degree r (fun x => bits (R.image g) x + bits (V.image g) x) := by
  simp_rw [bits_image]
  exact hg _ h

theorem preserves_flat {A J : Cube m} {j : Fin m} (h : j ∉ A)
    (hJ : A ⊆ J → j ∈ J) : J.powerset.image (change A j h) = J.powerset := by
  have sub (x : Cube m) (hx : x ⊆ J) : flip A j x ⊆ J := by
    intro i hi
    rw [mem_flip] at hi
    split at hi
    · rename_i hh
      exact hh.1.symm ▸ hJ (hh.2.trans hx)
    · exact hx hi
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_powerset.mpr (sub y (mem_powerset.mp hy))
  · intro hx
    exact mem_image.mpr ⟨_,mem_powerset.mpr (sub x (mem_powerset.mp hx)),flip_flip A j h x⟩

theorem recover_shear (hr : r < m) (I : Object r m) (a j : Fin m) (h : j ≠ a)
    (hi : a ∈ I.val → j ∈ I.val) {R : Finset (Cube m)} (hR : Recover (monomial r m) I R) :
    Recover (monomial r m) I (R.image (change {a} j (by simpa))) := by
  have hj : j ∉ ({a} : Cube m) := by simpa
  have hf := preserves_flat (J := I.val) hj (by simpa)
  have hh := preserve_coset (change {a} j hj)
    (fun _ hc => degree_flip (A := {a}) (by simp) j hc) ((coset I hr).mp hR)
  rw [hf] at hh
  exact (coset I hr).mpr hh

/-- A price invariant under shears controlled by a fixed present bit
is unchanged when any other free bits are erased. -/
theorem reduce_weight {w : Cube m → ℝ} (a : Fin m) (T : Cube m)
    (hw : ∀ j ∈ T, j ≠ a → ∀ x, w (flip {a} j x) = w x)
    (x : Cube m) (ha : a ∈ x) : w x = w (x \ (T.erase a)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    have h := ih (fun b hb => hw b (mem_insert_of_mem hb))
    by_cases hja : j = a
    · simpa [hja] using h
    by_cases hx : j ∈ x
    · have he : flip {a} j (x \ T.erase a) = x \ (insert j T).erase a := by
        ext i
        simp only [mem_flip, singleton_subset_iff, mem_sdiff,mem_erase,mem_insert]
        grind
      rw [← he,hw _ (mem_insert_self _ _) hja]
      exact h
    · have he : x \ (insert j T).erase a = x \ T.erase a := by
        ext; simp only [mem_sdiff,mem_erase,mem_insert]; grind
      rwa [he]

theorem constant_off_flat {w : Cube m → ℝ} {J : Cube m}
    (hw : ∀ a ∉ J, ∀ j, j ≠ a → ∀ x, w (flip {a} j x) = w x)
    {x y : Cube m} (hx : ¬x ⊆ J) (hy : ¬y ⊆ J) : w x = w y := by
  have aux (a : Fin m) (ha : a ∉ J) (z : Cube m) (hz : a ∈ z) : w z = w {a} := by
    have h := reduce_weight (w := w) a univ (fun j _ => hw a ha j) z hz
    have he : z \ (univ.erase a) = {a} := by ext; simp; grind
    rwa [he] at h
  obtain ⟨a,ha,hA⟩ := not_subset.mp hx
  obtain ⟨b,hb,hB⟩ := not_subset.mp hy
  exact (aux a hA x ha).trans (((aux a hA univ (mem_univ _)).symm.trans
    (aux b hB univ (mem_univ _))).trans (aux b hB y hb).symm)


def translate (y : Cube m) : Equiv.Perm (Cube m) where
  toFun := fun x => x ∆ y
  invFun := fun x => x ∆ y
  left_inv := by intro x; ext; simp only [mem_symmDiff]; grind
  right_inv := by intro x; ext; simp only [mem_symmDiff]; grind

theorem degree_translate (y : Cube m) {c : Cube m → ZMod 2} (hc : Degree r c) :
    Degree r (fun x => c ((translate y).symm x)) := by
  induction y using Finset.induction_on with
  | empty =>
    have he (x : Cube m) : x ∆ ∅ = x := by ext; simp [mem_symmDiff]
    simpa [translate,he] using hc
  | @insert j y hj ih =>
    have he : (fun x => c ((translate (insert j y)).symm x)) =
        (fun x => c ((translate y).symm (flip ∅ j x))) := by
      funext x
      congr 1
      change x ∆ (insert j y) = (flip ∅ j x) ∆ y
      ext
      simp only [mem_symmDiff,mem_insert,mem_flip,empty_subset]
      grind
    rw [he]
    exact degree_flip (A := ∅) (by simp) j ih

theorem systematic_coset {I : Type} [Fintype I] [DecidableEq I] {s : I ↪ Cube m}
    {G : I → Cube m → ZMod 2} (hs : Systematic G s) (hg : Generates r G)
    (hr : r < m) (i : I) (R : Finset (Cube m)) :
    Recover G i R ↔ Degree (m-r-1) (fun x => bits R x + bits {s i} x) := by
  refine ⟨recovery_dual hs hg,?_⟩
  intro hc j
  have hj : Degree r (G j) := by
    apply (hg _).mpr
    refine ⟨fun k => if k = j then 1 else 0,?_⟩
    funext x
    simp [Word,ite_mul]
  obtain ⟨u,he⟩ := (degree_iff _).mp hj
  have hh : (∑ x, (bits R x + bits {s i} x) * G j x) = 0 := by
    rw [← he]
    unfold Word monomial
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun J _ => ?_
    have hterm (x : Cube m) : (bits R x + bits {s i} x) * u J * mono J.val x =
        u J * ((bits R x + bits {s i} x) * mono J.val x) := by
      rw [mul_comm _ (u J),mul_assoc]
    simp_rw [hterm,← mul_sum,degree_dual hr hc J.val J.property,mul_zero]
  simp_rw [add_mul,sum_add_distrib,dot_bits,sum_singleton,hs i j] at hh
  exact add_right_cancel (hh.trans (CharTwo.add_self_eq_zero _).symm)

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
