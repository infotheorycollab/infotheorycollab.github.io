import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Data.Finite.Perm
import Mathlib.Tactic.Group

/-! Chief series and the solvable conjugation kernel (Theorem 3, Step 4).

* `exists_chiefSeries`: every finite group has a chief series
  `1 = F_0 < F_1 < ... < F_ℓ = F` of normal subgroups with no normal subgroup strictly between
  consecutive terms.
* `CK L M hL`: the elements of `F` acting trivially on `M/L` by conjugation.
  `index_CK_le`: `[F : CK L M] ≤ |M/L|!`.
* `isSolvable_of_le_CK`: a subgroup contained in `CK F_j F_{j+1}` for every nonabelian factor
  `F_{j+1}/F_j` is solvable. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

variable {F : Type*} [Group F]

/-- `L < M` are normal subgroups with no normal subgroup strictly between them. -/
structure ChiefStep (L M : Subgroup F) : Prop where
  normL : L.Normal
  normM : M.Normal
  le : L ≤ M
  ne : L ≠ M
  min : ∀ X : Subgroup F, X.Normal → L ≤ X → X ≤ M → X = L ∨ X = M

/-- A chief series of `F`. -/
structure ChiefSeries (F : Type*) [Group F] where
  len : ℕ
  f : ℕ → Subgroup F
  zero : f 0 = ⊥
  top : f len = ⊤
  step : ∀ j < len, ChiefStep (f j) (f (j + 1))

section Exists

variable [Finite F]

theorem exists_chiefStep {N : Subgroup F} (hN : N.Normal) (hne : N ≠ ⊤) :
    ∃ M, ChiefStep N M := by
  classical
  have hex : ∃ k, ∃ M : Subgroup F, M.Normal ∧ N < M ∧ Nat.card M = k :=
    ⟨_, ⊤, inferInstance, lt_top_iff_ne_top.mpr hne, rfl⟩
  obtain ⟨M, hMn, hNM, hMk⟩ := Nat.find_spec hex
  have hmin : ∀ X : Subgroup F, X.Normal → N < X → Nat.card M ≤ Nat.card X := by
    intro X hX hNX
    rw [hMk]
    exact Nat.find_min' hex ⟨X, hX, hNX, rfl⟩
  refine ⟨M, hN, hMn, hNM.le, hNM.ne, fun X hX hNX hXM => ?_⟩
  by_cases hXN : X = N
  · exact Or.inl hXN
  · right
    have h1 := hmin X hX (lt_of_le_of_ne hNX (Ne.symm hXN))
    exact Subgroup.eq_of_le_of_card_ge hXM h1

theorem exists_chiefSeries_from : ∀ N : Subgroup F, N.Normal →
    ∃ (ℓ : ℕ) (f : ℕ → Subgroup F), f 0 = N ∧ f ℓ = ⊤ ∧ ∀ j < ℓ, ChiefStep (f j) (f (j + 1)) := by
  intro N
  induction hn : N.index using Nat.strong_induction_on generalizing N with
  | _ n ih =>
    intro hN
    by_cases htop : N = ⊤
    · exact ⟨0, fun _ => N, rfl, htop, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · obtain ⟨M, hM⟩ := exists_chiefStep hN htop
      have hlt : M.index < n := by
        rw [← hn]
        exact Subgroup.index_strictAnti (lt_of_le_of_ne hM.le hM.ne)
      obtain ⟨ℓ, f, hf0, hfl, hfs⟩ := ih _ hlt M rfl hM.normM
      refine ⟨ℓ + 1, fun j => Nat.casesOn j N f, rfl, hfl, fun j hj => ?_⟩
      rcases j with _ | j
      · simpa [hf0] using hM
      · exact hfs j (by omega)

theorem exists_chiefSeries : Nonempty (ChiefSeries F) := by
  obtain ⟨ℓ, f, h0, hl, hs⟩ := exists_chiefSeries_from (⊥ : Subgroup F) inferInstance
  exact ⟨⟨ℓ, f, h0, hl, hs⟩⟩

end Exists

section Kernel

/-- Elements acting trivially by conjugation on `M/L`. -/
def CK (L M : Subgroup F) (hL : L.Normal) : Subgroup F where
  carrier := {g | ∀ m ∈ M, g * m * g⁻¹ * m⁻¹ ∈ L}
  one_mem' := by
    intro m _
    simp [L.one_mem]
  mul_mem' {a b} ha hb := by
    intro m hm
    have e : a * b * m * (a * b)⁻¹ * m⁻¹ =
        (a * (b * m * b⁻¹ * m⁻¹) * a⁻¹) * (a * m * a⁻¹ * m⁻¹) := by group
    rw [e]
    exact L.mul_mem (hL.conj_mem _ (hb m hm) a) (ha m hm)
  inv_mem' {a} ha := by
    intro m hm
    have e : a⁻¹ * m * a⁻¹⁻¹ * m⁻¹ = a⁻¹ * (a * m * a⁻¹ * m⁻¹)⁻¹ * a⁻¹⁻¹ := by group
    rw [e]
    exact hL.conj_mem _ (L.inv_mem (ha _ hm)) a⁻¹

theorem mem_CK {L M : Subgroup F} {hL : L.Normal} {g : F} :
    g ∈ CK L M hL ↔ ∀ m ∈ M, g * m * g⁻¹ * m⁻¹ ∈ L := Iff.rfl

/-- The order of the factor `M/L`. -/
noncomputable def factorCard (L M : Subgroup F) (hL : L.Normal) : ℕ :=
  Nat.card (M.map (@QuotientGroup.mk' F _ L hL))

theorem index_CK_le [Finite F] (L M : Subgroup F) (hL : L.Normal) (hM : M.Normal) :
    (CK L M hL).index ≤ (factorCard L M hL).factorial := by
  classical
  have := hL
  set q := QuotientGroup.mk' L
  set X := M.map q
  have hX : X.Normal := Subgroup.Normal.map hM q (QuotientGroup.mk'_surjective L)
  let ψ : F →* Equiv.Perm X := (MulAut.toPerm (↥X)).comp ((MulAut.conjNormal (H := X)).comp q)
  have hker : ψ.ker ≤ CK L M hL := by
    intro g hg m hm
    rw [MonoidHom.mem_ker] at hg
    have h1 : ((MulAut.conjNormal (H := X) (q g) ⟨q m, Subgroup.mem_map_of_mem q hm⟩ : X) :
        F ⧸ L) = q m := by
      have := congrArg Subtype.val (Equiv.ext_iff.mp hg ⟨q m, Subgroup.mem_map_of_mem q hm⟩)
      exact this
    rw [MulAut.conjNormal_apply] at h1
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    have : (q g : F ⧸ L) * q m * (q g)⁻¹ = q m := h1
    simp only [q, QuotientGroup.mk'_apply] at this
    rw [this, mul_inv_cancel]
  calc (CK L M hL).index ≤ ψ.ker.index :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
          (Subgroup.index_dvd_of_le hker)
    _ = Nat.card ψ.range := Subgroup.index_ker ψ
    _ ≤ Nat.card (Equiv.Perm X) := Subgroup.card_le_card_group _
    _ = (factorCard L M hL).factorial := by rw [Nat.card_perm]; rfl

end Kernel

section Solvable

/-- In a nonabelian chief factor, the elements of `M` acting trivially on `M/L` lie in `L`. -/
theorem inf_CK_le {L M : Subgroup F} (hs : ChiefStep L M) (hna : ¬ ⁅M, M⁆ ≤ L) :
    CK L M hs.normL ⊓ M ≤ L := by
  have hL := hs.normL
  have hM := hs.normM
  let Z := CK L M hs.normL ⊓ M
  have hZ : Z.Normal := by
    refine ⟨fun z hz g => ⟨fun m hm => ?_, hM.conj_mem z hz.2 g⟩⟩
    have hm' : g⁻¹ * m * g ∈ M := by simpa using hM.conj_mem m hm g⁻¹
    have e : g * z * g⁻¹ * m * (g * z * g⁻¹)⁻¹ * m⁻¹ =
        g * (z * (g⁻¹ * m * g) * z⁻¹ * (g⁻¹ * m * g)⁻¹) * g⁻¹ := by group
    rw [e]
    exact hL.conj_mem _ (hz.1 _ hm') g
  have hLZ : L ≤ Z := by
    intro l hl
    refine ⟨fun m hm => ?_, hs.le hl⟩
    have e : l * m * l⁻¹ * m⁻¹ = l * (m * l⁻¹ * m⁻¹) := by group
    rw [e]
    exact L.mul_mem hl (by simpa using hL.conj_mem _ (L.inv_mem hl) m)
  rcases hs.min Z hZ hLZ inf_le_right with h | h
  · exact h.le
  · exfalso
    apply hna
    rw [Subgroup.commutator_le]
    intro a ha b hb
    have haZ : a ∈ Z := h ▸ ha
    rw [commutatorElement_def]
    exact haZ.1 b hb

/-- A subgroup acting trivially on every nonabelian chief factor is solvable. -/
theorem isSolvable_of_le_CK (cs : ChiefSeries F) (H₀ : Subgroup F)
    (hH₀ : ∀ (j : ℕ) (hj : j < cs.len), ¬ ⁅cs.f (j + 1), cs.f (j + 1)⁆ ≤ cs.f j →
      H₀ ≤ CK (cs.f j) (cs.f (j + 1)) (cs.step j hj).normL) :
    Group.IsSolvable H₀ := by
  -- consecutive terms of `H₀ ⊓ F_j` have abelian quotients
  have hstep : ∀ j < cs.len,
      ⁅H₀ ⊓ cs.f (j + 1), H₀ ⊓ cs.f (j + 1)⁆ ≤ H₀ ⊓ cs.f j := by
    intro j hj
    refine le_inf ?_ ?_
    · rw [Subgroup.commutator_le]
      intro a ha b hb
      rw [commutatorElement_def]
      exact H₀.mul_mem (H₀.mul_mem (H₀.mul_mem ha.1 hb.1) (H₀.inv_mem ha.1)) (H₀.inv_mem hb.1)
    · by_cases hab : ⁅cs.f (j + 1), cs.f (j + 1)⁆ ≤ cs.f j
      · exact (Subgroup.commutator_mono inf_le_right inf_le_right).trans hab
      · have h1 : H₀ ⊓ cs.f (j + 1) ≤ cs.f j :=
          (inf_le_inf_right _ (hH₀ j hj hab)).trans (inf_CK_le (cs.step j hj) hab)
        refine (Subgroup.commutator_mono h1 le_rfl).trans ?_
        rw [Subgroup.commutator_le]
        intro a ha b hb
        rw [commutatorElement_def]
        have := (cs.step j hj).normL
        have hb' : b ∈ cs.f j := h1 hb
        exact (cs.f j).mul_mem ((cs.f j).mul_mem ((cs.f j).mul_mem ha hb') ((cs.f j).inv_mem ha))
          ((cs.f j).inv_mem hb')
  have hD : ∀ k, (Subgroup.derivedSeries H₀ k).map H₀.subtype ≤ H₀ ⊓ cs.f (cs.len - k) := by
    intro k
    induction k with
    | zero =>
      rw [Subgroup.derivedSeries_zero, Nat.sub_zero, cs.top, inf_top_eq]
      exact Subgroup.map_subtype_le _
    | succ k ih =>
      rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator]
      by_cases hk : k < cs.len
      · have h := hstep (cs.len - k - 1) (by omega)
        rw [show cs.len - k - 1 + 1 = cs.len - k by omega] at h
        rw [show cs.len - (k + 1) = cs.len - k - 1 by omega]
        exact (Subgroup.commutator_mono ih ih).trans h
      · have hz : cs.len - k = 0 := by omega
        rw [hz, cs.zero, inf_bot_eq] at ih
        rw [le_bot_iff.mp ih, Subgroup.commutator_bot_left]
        exact bot_le
  refine ⟨⟨cs.len, ?_⟩⟩
  have h := hD cs.len
  rw [Nat.sub_self, cs.zero, inf_bot_eq, le_bot_iff] at h
  exact (Subgroup.map_eq_bot_iff_of_injective _ H₀.subtype_injective).mp h

end Solvable

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
