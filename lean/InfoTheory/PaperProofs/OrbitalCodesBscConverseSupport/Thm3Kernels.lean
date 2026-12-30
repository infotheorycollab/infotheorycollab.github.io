import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.ChiefSeries
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Finite.Perm

/-! Kernels on projected codeword sets and mark counting (Theorem 3, Steps 1 and 2).

For `G ≤ Sym(α)`, a word `v` and a coordinate `i`, `codeKer G v i` is the set of `k ∈ G`
that act trivially on every codeword of `vG` restricted to the coordinate orbit of `i`:
`v (g (k (a i))) = v (g (a i))` for all `g, a ∈ G`. It is the kernel `ker π_O` of the paper,
for `O` the orbit of `i`.

* `codeKer_normal`, `codeKer_smul`: normal in `G`, and constant on coordinate orbits.
* `index_codeKer_le`: `[G : ker π_O] ≤ |O|!`.
* `inf_le_of_marked`, `factorCard_le_index`: at a marked orbit of a chief factor `M/L`,
  `M ∩ ker π_O ≤ L`, so `|M/L| ≤ [G : ker π_O]`.
* `card_marks_le_index`: each orbit is marked at most `[G : ker π_O]` times along a chief
  series (in fact at most `log₂` of it). -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv

section Kernel

variable {α : Type*} (G : Subgroup (Perm α)) (v : α → Bool)

/-- The kernel of the action of `G` on the codewords of `vG` restricted to the coordinate
orbit of `i`. -/
def codeKer (i : α) : Subgroup G where
  carrier := {k | ∀ g a : G, v ((g : Perm α) ((k : Perm α) ((a : Perm α) i))) =
    v ((g : Perm α) ((a : Perm α) i))}
  mul_mem' {k₁ k₂} h₁ h₂ g a := by
    have e := h₂ (g * k₁) a
    simp only [Subgroup.coe_mul, Perm.mul_apply] at e ⊢
    rw [e]
    exact h₁ g a
  one_mem' g a := by simp
  inv_mem' {k} hk g a := by
    have e := hk (g * k⁻¹) a
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply] at e ⊢
    simpa using e.symm

variable {G v}

theorem mem_codeKer {i : α} {k : G} :
    k ∈ codeKer G v i ↔ ∀ g a : G, v ((g : Perm α) ((k : Perm α) ((a : Perm α) i))) =
      v ((g : Perm α) ((a : Perm α) i)) := Iff.rfl

/-- A kernel element acts trivially at every coordinate of the orbit, on every codeword. -/
theorem codeKer_apply {i : α} {k : G} (hk : k ∈ codeKer G v i) (g : G) :
    v ((g : Perm α) ((k : Perm α) i)) = v ((g : Perm α) i) := by
  simpa using hk g 1

theorem codeKer_normal (i : α) : (codeKer G v i).Normal := by
  refine ⟨fun k hk h g a => ?_⟩
  have e := hk (g * h) (h⁻¹ * a)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply] at e ⊢
  simpa using e

theorem codeKer_smul (i : α) (b : G) : codeKer G v ((b : Perm α) i) = codeKer G v i := by
  ext k
  constructor
  · intro hk g a
    have e := hk g (a * b⁻¹)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply] at e
    simpa using e
  · intro hk g a
    have e := hk g (a * b)
    simpa only [Subgroup.coe_mul, Perm.mul_apply] using e

/-- `[G : ker π_O] ≤ |O|!` for the coordinate orbit `O` of `i`. -/
theorem index_codeKer_le [Finite α] (i : α) :
    (codeKer G v i).index ≤ (Nat.card (MulAction.orbit G i)).factorial := by
  classical
  let φ := MulAction.toPermHom G (MulAction.orbit G i)
  have hker : φ.ker ≤ codeKer G v i := by
    intro k hk g a
    rw [MonoidHom.mem_ker] at hk
    have hx := congrArg Subtype.val
      (Equiv.ext_iff.mp hk ⟨a • i, MulAction.mem_orbit i a⟩)
    change ((k • (a • i) : α)) = a • i at hx
    rw [Subgroup.smul_def, Subgroup.smul_def, Perm.smul_def, Perm.smul_def] at hx
    rw [hx]
  have : Finite G := inferInstance
  calc (codeKer G v i).index ≤ φ.ker.index :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
          (Subgroup.index_dvd_of_le hker)
    _ = Nat.card φ.range := Subgroup.index_ker φ
    _ ≤ Nat.card (Perm (MulAction.orbit G i)) := Subgroup.card_le_card_group _
    _ = (Nat.card (MulAction.orbit G i)).factorial := Nat.card_perm

end Kernel

section Marks

variable {F : Type*} [Group F]

/-- At a marked orbit (`M ≰ L ⊔ K`) of a chief factor `M/L`, `M ⊓ K ≤ L`. -/
theorem inf_le_of_marked {L M K : Subgroup F} (hs : ChiefStep L M) (hK : K.Normal)
    (hm : ¬ M ≤ L ⊔ K) : M ⊓ K ≤ L := by
  have := hs.normL
  have := hs.normM
  rcases hs.min ((M ⊓ K) ⊔ L) inferInstance le_sup_right (sup_le inf_le_left hs.le) with h | h
  · exact le_sup_left.trans h.le
  · exfalso
    apply hm
    rw [← h]
    exact sup_le (inf_le_right.trans le_sup_right) le_sup_left

/-- If `M ⊓ K ≤ L`, then `|M/L| ≤ [F : K]`. -/
theorem factorCard_le_index [Finite F] {L M K : Subgroup F} (hL : L.Normal) (h : M ⊓ K ≤ L) :
    factorCard L M hL ≤ K.index := by
  let φ := (QuotientGroup.mk' L).comp M.subtype
  have hr : φ.range = M.map (QuotientGroup.mk' L) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hk : K.subgroupOf M ≤ φ.ker := by
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact h ⟨x.2, hx⟩
  unfold factorCard
  rw [← hr, ← Subgroup.index_ker]
  calc φ.ker.index ≤ (K.subgroupOf M).index := Subgroup.index_antitone hk
    _ = K.relIndex M := rfl
    _ ≤ K.relIndex ⊤ := Subgroup.relIndex_le_of_le_right le_top
        (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)
    _ = K.index := Subgroup.relIndex_top_right K

open Classical in
/-- Along a chain of subgroups, the number of strict steps `s` satisfies
`2^s · [F : X_k] ≤ [F : X_0]`. -/
theorem two_pow_strict_mul_index_le [Finite F] (X : ℕ → Subgroup F) :
    ∀ k, (∀ j < k, X j ≤ X (j + 1)) →
      2 ^ ((Finset.range k).filter (fun j => X j ≠ X (j + 1))).card * (X k).index ≤
        (X 0).index := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hX
    have ih' := ih (fun j hj => hX j (by omega))
    rw [Finset.range_add_one, Finset.filter_insert]
    have hk : k ∉ (Finset.range k).filter (fun j => X j ≠ X (j + 1)) := by simp
    by_cases hs : X k ≠ X (k + 1)
    · rw [if_pos hs, Finset.card_insert_of_notMem hk, pow_succ]
      have hle := hX k (by omega)
      have hmul := Subgroup.relIndex_mul_index hle
      have h1 : (X k).relIndex (X (k + 1)) ≠ 1 := by
        rw [Ne, Subgroup.relIndex_eq_one]
        exact fun h => hs (le_antisymm hle h)
      have h0 : (X k).relIndex (X (k + 1)) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hmul
        exact Subgroup.index_ne_zero_of_finite hmul.symm
      have h2 : 2 * (X (k + 1)).index ≤ (X k).index := by
        rw [← hmul]
        exact Nat.mul_le_mul_right _ (by omega)
      calc 2 ^ ((Finset.range k).filter (fun j => X j ≠ X (j + 1))).card * 2 *
            (X (k + 1)).index
          = 2 ^ ((Finset.range k).filter (fun j => X j ≠ X (j + 1))).card *
            (2 * (X (k + 1)).index) := by ring
        _ ≤ 2 ^ ((Finset.range k).filter (fun j => X j ≠ X (j + 1))).card * (X k).index :=
            Nat.mul_le_mul_left _ h2
        _ ≤ (X 0).index := ih'
    · rw [if_neg hs]
      push_neg at hs
      rw [← hs]
      exact ih'

open Classical in
/-- Each normal subgroup `K` is "marked" (`F_{j+1} ≰ F_j ⊔ K`) at no more than `[F : K]` steps
of a chief series. -/
theorem card_marks_le_index [Finite F] (cs : ChiefSeries F) (K : Subgroup F) :
    ((Finset.range cs.len).filter (fun j => ¬ cs.f (j + 1) ≤ cs.f j ⊔ K)).card ≤ K.index := by
  let X : ℕ → Subgroup F := fun j => cs.f j ⊔ K
  have hX : ∀ j < cs.len, X j ≤ X (j + 1) :=
    fun j hj => sup_le_sup_right (cs.step j hj).le K
  have h := two_pow_strict_mul_index_le X cs.len hX
  have hsub : (Finset.range cs.len).filter (fun j => ¬ cs.f (j + 1) ≤ cs.f j ⊔ K) ⊆
      (Finset.range cs.len).filter (fun j => X j ≠ X (j + 1)) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, fun he => hj.2 ?_⟩
    have h1 : cs.f (j + 1) ≤ X (j + 1) := le_sup_left
    rw [← he] at h1
    exact h1
  have hX0 : X 0 = K := by simp [X, cs.zero]
  rw [hX0] at h
  have hpos : 1 ≤ (X cs.len).index := Nat.one_le_iff_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  calc ((Finset.range cs.len).filter (fun j => ¬ cs.f (j + 1) ≤ cs.f j ⊔ K)).card
      ≤ ((Finset.range cs.len).filter (fun j => X j ≠ X (j + 1))).card :=
        Finset.card_le_card hsub
    _ ≤ 2 ^ ((Finset.range cs.len).filter (fun j => X j ≠ X (j + 1))).card :=
        (Nat.lt_two_pow_self).le
    _ ≤ 2 ^ ((Finset.range cs.len).filter (fun j => X j ≠ X (j + 1))).card *
        (X cs.len).index := Nat.le_mul_of_pos_right _ hpos
    _ ≤ K.index := h

end Marks

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
