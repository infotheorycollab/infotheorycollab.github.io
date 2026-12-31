import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Defs

/-!
# Heralded network coding on `K_{2,m}`: polymatroid converse bounds

For the networks `Q_m` (`QNet m`) and `H_m` (`HNet m`) on `K_{2,m}` we prove, for every
set function `h` with the Gibbs–Markov profile properties `ProfileProps`, the linear converse
bounds in `log₂ q`, `log₂ D`, `log₂ r`:

* `qnet_decode : (3m-2) log q ≤ 2m log D + m log r`;
* `qnet_gap : (4m-4) log q - 2m log D - (m+1) log r ≤ Γ`;
* `hnet_gap : (3m-1) log q - 2m log D - (m+1) log r ≤ Γ`;

and the coset (Bethe, `Γ ≤ 0`) corollaries.  The arguments use only the polymatroid axioms,
the caps, the joint-message bound and the single-vertex Markov equalities.
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.HeraldedNetworkCoding.KTwoM

open InfoTheory.PaperProofs.HeraldedNetworkCoding

/-! ### Polymatroid toolkit -/

section Toolkit

variable {n : ℕ} {h : Finset (Fin n) → ℝ}

theorem pm_mono (hp : IsPolymatroid n h) {S T : Finset (Fin n)} (hST : S ⊆ T) : h S ≤ h T :=
  hp.2.1 S T hST

theorem pm_submod (hp : IsPolymatroid n h) (S T : Finset (Fin n)) :
    h (S ∪ T) + h (S ∩ T) ≤ h S + h T :=
  hp.2.2 S T

theorem pm_nonneg (hp : IsPolymatroid n h) (S : Finset (Fin n)) : 0 ≤ h S := by
  have := pm_mono hp (empty_subset S); rw [hp.1] at this; exact this

theorem pm_subadd (hp : IsPolymatroid n h) (S T : Finset (Fin n)) : h (S ∪ T) ≤ h S + h T := by
  have := pm_submod hp S T; have := pm_nonneg hp (S ∩ T); linarith

theorem pm_subadd_biUnion (hp : IsPolymatroid n h) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Finset (Fin n)) : h (s.biUnion f) ≤ ∑ i ∈ s, h (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hp.1]
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := pm_subadd hp (f a) (s.biUnion f); linarith

/-- `Y` is a function of `X` in the polymatroid `h`. -/
def Fn (h : Finset (Fin n) → ℝ) (Y X : Finset (Fin n)) : Prop := h (Y ∪ X) ≤ h X

theorem fn_le (hp : IsPolymatroid n h) {Y X : Finset (Fin n)} (hf : Fn h Y X) : h Y ≤ h X :=
  le_trans (pm_mono hp subset_union_left) hf

theorem fn_mono (hp : IsPolymatroid n h) {Y X X' : Finset (Fin n)} (hf : Fn h Y X)
    (hX : X ⊆ X') : Fn h Y X' := by
  unfold Fn at *
  have h1 := pm_submod hp (Y ∪ X) X'
  have e1 : (Y ∪ X) ∪ X' = Y ∪ X' := by
    rw [union_assoc, union_eq_right.2 hX]
  have h2 : h X ≤ h ((Y ∪ X) ∩ X') :=
    pm_mono hp (subset_inter subset_union_right hX)
  rw [e1] at h1; linarith

theorem fn_sub (hp : IsPolymatroid n h) {Y Y' X : Finset (Fin n)} (hf : Fn h Y X)
    (hY : Y' ⊆ Y) : Fn h Y' X :=
  le_trans (pm_mono hp (union_subset_union hY (subset_refl X))) hf

theorem fn_union (hp : IsPolymatroid n h) {Y Y' X : Finset (Fin n)} (hf : Fn h Y X)
    (hf' : Fn h Y' X) : Fn h (Y ∪ Y') X := by
  unfold Fn at *
  have h1 := pm_submod hp (Y ∪ X) (Y' ∪ X)
  have e1 : (Y ∪ X) ∪ (Y' ∪ X) = (Y ∪ Y') ∪ X := by
    ext x; simp only [mem_union]; tauto
  have h2 : h X ≤ h ((Y ∪ X) ∩ (Y' ∪ X)) :=
    pm_mono hp (subset_inter subset_union_right subset_union_right)
  rw [e1] at h1; linarith

/-- Common information: a common function of `X` and `X'` is bounded by `I(X;X')`. -/
theorem common_info (hp : IsPolymatroid n h) {Y X X' : Finset (Fin n)} (hf : Fn h Y X)
    (hf' : Fn h Y X') : h Y + h (X ∪ X') ≤ h X + h X' := by
  unfold Fn at *
  have h1 := pm_submod hp (Y ∪ X) (Y ∪ X')
  have h2 : h (X ∪ X') ≤ h ((Y ∪ X) ∪ (Y ∪ X')) :=
    pm_mono hp (union_subset_union subset_union_right subset_union_right)
  have h3 : h Y ≤ h ((Y ∪ X) ∩ (Y ∪ X')) :=
    pm_mono hp (subset_inter subset_union_left subset_union_left)
  linarith

/-- Chain rule bound over an increasing union, with a common function `Y` of every piece. -/
theorem chain (hp : IsPolymatroid n h) {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (s : ι → Finset (Fin n)) (Y : Finset (Fin n)) (hY : ∀ j ∈ J, Fn h Y (s j)) :
    h (J.biUnion s) + J.card * h Y ≤ ∑ j ∈ J, h (s j) + h Y := by
  induction J using Finset.induction_on with
  | empty => simp [hp.1, pm_nonneg hp Y]
  | insert a J ha ih =>
    have ih := ih (fun j hj => hY j (mem_insert_of_mem hj))
    rw [biUnion_insert, sum_insert ha, card_insert_of_notMem ha]
    push_cast
    rcases J.eq_empty_or_nonempty with hJ | ⟨j, hj⟩
    · subst hJ; simp
    · have hfa := hY a (mem_insert_self a J)
      have hfU : Fn h Y (J.biUnion s) :=
        fn_mono hp (hY j (mem_insert_of_mem hj)) (subset_biUnion_of_mem s hj)
      have := common_info hp hfa hfU
      linarith

end Toolkit

/-! ### Generic network facts -/

namespace Gen

variable (N : Net)

@[simp] theorem msgIdx_inj (i j : Fin N.a) : N.msgIdx i = N.msgIdx j ↔ i = j := by
  unfold Net.msgIdx; simp [Fin.ext_iff]

@[simp] theorem edgeIdx_inj (e f : Fin N.b) : N.edgeIdx e = N.edgeIdx f ↔ e = f := by
  unfold Net.edgeIdx; simp [Fin.ext_iff]

@[simp] theorem msgIdx_ne_edgeIdx (i : Fin N.a) (e : Fin N.b) : N.msgIdx i = N.edgeIdx e ↔ False := by
  unfold Net.msgIdx Net.edgeIdx; simp only [Fin.ext_iff, Fin.coe_castAdd, Fin.coe_natAdd,
    iff_false]; have := i.isLt; omega

@[simp] theorem edgeIdx_ne_msgIdx (i : Fin N.a) (e : Fin N.b) : N.edgeIdx e = N.msgIdx i ↔ False := by
  rw [eq_comm]; exact msgIdx_ne_edgeIdx N i e

theorem idx_cases (x : Fin (N.a + N.b)) : (∃ i, x = N.msgIdx i) ∨ ∃ e, x = N.edgeIdx e :=
  Fin.addCases (motive := fun x => (∃ i, x = N.msgIdx i) ∨ ∃ e, x = N.edgeIdx e)
    (fun i => Or.inl ⟨i, rfl⟩) (fun e => Or.inr ⟨e, rfl⟩) x

theorem msg_mem_sc (V : Finset (Fin N.nv)) (i : Fin N.a) :
    N.msgIdx i ∈ N.sideSet V ∪ N.cutSet V ↔ ∃ v ∈ V, v ∈ N.sees i := by
  unfold Net.sideSet Net.cutSet; simp

theorem edge_mem_sc (V : Finset (Fin N.nv)) (e : Fin N.b) :
    N.edgeIdx e ∈ N.sideSet V ∪ N.cutSet V ↔ N.src e ∈ V ∨ N.dst e ∈ V := by
  unfold Net.sideSet Net.cutSet; simp; tauto

theorem msg_not_mem_cut (V : Finset (Fin N.nv)) (i : Fin N.a) : N.msgIdx i ∉ N.cutSet V := by
  unfold Net.cutSet; simp

theorem edge_mem_cut (V : Finset (Fin N.nv)) (e : Fin N.b) :
    N.edgeIdx e ∈ N.cutSet V ↔ ¬ (N.src e ∈ V ↔ N.dst e ∈ V) := by
  unfold Net.cutSet; simp

theorem msg_not_mem_star (v : Fin N.nv) (i : Fin N.a) : N.msgIdx i ∉ N.star v := by
  unfold Net.star; simp

theorem edge_mem_star (v : Fin N.nv) (e : Fin N.b) :
    N.edgeIdx e ∈ N.star v ↔ N.src e = v ∨ N.dst e = v := by
  unfold Net.star; simp

theorem msg_mem_image (I : Finset (Fin N.a)) (i : Fin N.a) :
    N.msgIdx i ∈ I.image N.msgIdx ↔ i ∈ I := by simp

theorem edge_not_mem_msgimage (I : Finset (Fin N.a)) (e : Fin N.b) :
    N.edgeIdx e ∉ I.image N.msgIdx := by simp

theorem edge_mem_allEdges (e : Fin N.b) : N.edgeIdx e ∈ N.allEdges := by
  unfold Net.allEdges; simp

theorem msg_not_mem_allEdges (i : Fin N.a) : N.msgIdx i ∉ N.allEdges := by
  unfold Net.allEdges; simp

theorem star_subset_allEdges (v : Fin N.nv) : N.star v ⊆ N.allEdges := by
  intro x hx
  rcases idx_cases N x with ⟨i, rfl⟩ | ⟨e, rfl⟩
  · exact absurd hx (msg_not_mem_star N v i)
  · exact edge_mem_allEdges N e

theorem allMsgs_eq (I : Finset (Fin N.a)) : N.allMsgs = I.image N.msgIdx ∪ Iᶜ.image N.msgIdx := by
  unfold Net.allMsgs
  rw [← image_union, union_compl]

variable {N} {q D r : ℕ} {h : Finset (Fin (N.a + N.b)) → ℝ}

theorem msg_upper (hP : N.ProfileProps q D r h) (I : Finset (Fin N.a)) :
    h (I.image N.msgIdx) ≤ (I.card : ℝ) * log2 q := by
  rw [← biUnion_singleton]
  refine (pm_subadd_biUnion hP.poly I _).trans ?_
  calc ∑ i ∈ I, h {N.msgIdx i} ≤ ∑ _i ∈ I, log2 q := sum_le_sum (fun i _ => hP.msgCap i)
    _ = (I.card : ℝ) * log2 q := by simp

/-- Lower bound on the entropy of any set of messages. -/
theorem msg_lower (hP : N.ProfileProps q D r h) (I : Finset (Fin N.a)) :
    (I.card : ℝ) * log2 q - log2 r ≤ h (I.image N.msgIdx) := by
  have h1 := hP.msgJoint
  rw [allMsgs_eq N I] at h1
  have h2 := pm_subadd hP.poly (I.image N.msgIdx) (Iᶜ.image N.msgIdx)
  have h3 := msg_upper hP Iᶜ
  have h4 : ((I.card : ℕ) : ℝ) + (Iᶜ.card : ℕ) = N.a := by
    have := card_add_card_compl I
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h5 : (N.a : ℝ) * log2 q = (I.card : ℝ) * log2 q + (Iᶜ.card : ℝ) * log2 q := by
    rw [← h4]; ring
  linarith

/-- Single-vertex Markov equality ⇒ the messages seen at `v` and elsewhere are functions of the
star of `v`. -/
theorem fn_of_markov (hP : N.ProfileProps q D r h) (hne : ∀ i, (N.sees i).Nonempty)
    (hloop : ∀ e, N.src e ≠ N.dst e) (v : Fin N.nv) (I : Finset (Fin N.a))
    (hI : ∀ i ∈ I, v ∈ N.sees i ∧ ∃ w, w ≠ v ∧ w ∈ N.sees i) :
    Fn h (I.image N.msgIdx) (N.star v) := by
  have hp := hP.poly
  have hM := hP.markov {v}
  have hcutC : N.cutSet ({v}ᶜ) = N.cutSet {v} := by
    unfold Net.cutSet; congr 1; ext e; simp only [mem_filter, mem_univ, true_and, mem_compl]; tauto
  have hU : (univ : Finset (Fin (N.a + N.b))) ⊆
      (N.sideSet {v} ∪ N.cutSet {v}) ∪ (N.sideSet ({v}ᶜ) ∪ N.cutSet {v}) := by
    intro x _
    rw [mem_union]
    rcases idx_cases N x with ⟨i, rfl⟩ | ⟨e, rfl⟩
    · obtain ⟨w, hw⟩ := hne i
      by_cases hwv : w = v
      · left; exact (msg_mem_sc N {v} i).2 ⟨w, mem_singleton.2 hwv, hw⟩
      · right; rw [← hcutC]; exact (msg_mem_sc N ({v}ᶜ) i).2 ⟨w, mem_compl.2 (mem_singleton.not.2 hwv), hw⟩
    · by_cases hs : N.src e = v
      · left; exact (edge_mem_sc N {v} e).2 (Or.inl (mem_singleton.2 hs))
      · right; rw [← hcutC]; exact (edge_mem_sc N ({v}ᶜ) e).2 (Or.inl (mem_compl.2 (mem_singleton.not.2 hs)))
  have hX : I.image N.msgIdx ∪ N.star v ⊆
      (N.sideSet {v} ∪ N.cutSet {v}) ∩ (N.sideSet ({v}ᶜ) ∪ N.cutSet {v}) := by
    intro x hx
    rw [mem_inter]
    rcases idx_cases N x with ⟨i, rfl⟩ | ⟨e, rfl⟩
    · have hi : i ∈ I := by
        rcases mem_union.1 hx with h1 | h1
        · exact (msg_mem_image N I i).1 h1
        · exact absurd h1 (msg_not_mem_star N v i)
      obtain ⟨hv, w, hwv, hw⟩ := hI i hi
      refine ⟨(msg_mem_sc N {v} i).2 ⟨v, mem_singleton_self v, hv⟩, ?_⟩
      rw [← hcutC]
      exact (msg_mem_sc N ({v}ᶜ) i).2 ⟨w, mem_compl.2 (mem_singleton.not.2 hwv), hw⟩
    · have he : N.src e = v ∨ N.dst e = v := by
        rcases mem_union.1 hx with h1 | h1
        · exact absurd h1 (edge_not_mem_msgimage N I e)
        · exact (edge_mem_star N v e).1 h1
      have hl := hloop e
      refine ⟨(edge_mem_sc N {v} e).2 (by simpa using he), ?_⟩
      rw [← hcutC]
      refine (edge_mem_sc N ({v}ᶜ) e).2 ?_
      simp only [mem_compl, mem_singleton]
      rcases he with he | he
      · right; rw [← he]; exact fun h' => hl h'.symm
      · left; rw [← he]; exact hl
  have hcut : N.cutSet {v} ⊆ N.star v := by
    intro x hx
    rcases idx_cases N x with ⟨i, rfl⟩ | ⟨e, rfl⟩
    · exact absurd hx (msg_not_mem_cut N _ i)
    · rw [edge_mem_cut, mem_singleton, mem_singleton] at hx
      rw [edge_mem_star]
      by_contra hc
      push_neg at hc
      exact hx ⟨fun h' => absurd h' hc.1, fun h' => absurd h' hc.2⟩
  unfold Fn
  have h1 := pm_submod hp (N.sideSet {v} ∪ N.cutSet {v}) (N.sideSet ({v}ᶜ) ∪ N.cutSet {v})
  have h2 := pm_mono hp hU
  have h3 := pm_mono hp hX
  have h4 := pm_mono hp hcut
  linarith

end Gen

/-! ### The `K_{2,m}` networks -/

/-- `K_{2,m}` with an arbitrary demand pattern `S`; `QNet m` and `HNet m` are instances. -/
abbrev K (m : ℕ) (S : Fin m → Finset (Fin (m + 2))) : Net where
  nv := m + 2
  b := 2 * m
  a := m
  src := k2mSrc m
  dst := k2mDst m
  sees := S

section K2m

variable {m : ℕ} {S : Fin m → Finset (Fin (m + 2))}

theorem src_val (e : Fin (2 * m)) : (k2mSrc m e).val = if e.val < m then 0 else 1 := by
  unfold k2mSrc; split <;> simp

theorem dst_val (e : Fin (2 * m)) : (k2mDst m e).val = e.val % m + 2 := rfl

theorem noloop (e : Fin (2 * m)) : k2mSrc m e ≠ k2mDst m e := by
  intro h
  have := congrArg Fin.val h
  rw [src_val, dst_val] at this
  split_ifs at this <;> omega

theorem src_ne_mid (e : Fin (2 * m)) (j : Fin m) : k2mSrc m e ≠ j.succ.succ := by
  intro h
  have := congrArg Fin.val h
  rw [src_val] at this
  simp only [Fin.val_succ] at this
  split_ifs at this <;> omega

theorem sum_edges (f : Fin (2 * m) → ℝ) :
    ∑ e, f e = ∑ j : Fin m, (f ⟨j, by have := j.isLt; omega⟩ + f ⟨m + j, by have := j.isLt; omega⟩) := by
  rw [← Fin.sum_congr' f (two_mul m).symm, Fin.sum_univ_add, ← sum_add_distrib]
  rfl

theorem sum_verts (f : Fin (m + 2) → ℝ) :
    ∑ v, f v = f 0 + f 1 + ∑ j : Fin m, f j.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 : (Fin.succ (0 : Fin (m + 1))) = 1 := by ext; simp
  rw [h1, ← add_assoc]

theorem star_mid_sub (j : Fin m) :
    (K m S).star j.succ.succ ⊆
      {(K m S).edgeIdx (⟨j, by have := j.isLt; omega⟩ : Fin (2 * m)),
        (K m S).edgeIdx (⟨m + j, by have := j.isLt; omega⟩ : Fin (2 * m))} := by
  intro x hx
  rcases Gen.idx_cases _ x with ⟨i, rfl⟩ | ⟨e, rfl⟩
  · exact absurd hx (Gen.msg_not_mem_star _ _ i)
  · rw [Gen.edge_mem_star] at hx
    have he : e.val < 2 * m := e.isLt
    have hd : e.val % m = j.val := by
      rcases hx with hx | hx
      · exact absurd hx (src_ne_mid e j)
      · have := congrArg Fin.val hx
        rw [dst_val] at this
        simp only [Fin.val_succ] at this
        omega
    rw [mem_insert, mem_singleton, Gen.edgeIdx_inj, Gen.edgeIdx_inj, Fin.ext_iff, Fin.ext_iff]
    rcases lt_or_ge e.val m with h1 | h1
    · left; rw [Nat.mod_eq_of_lt h1] at hd; exact hd
    · right; rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at hd; simp only; omega

theorem allEdges_sub_hubs : (K m S).allEdges ⊆ (K m S).star 0 ∪ (K m S).star 1 := by
  intro x hx
  rcases Gen.idx_cases _ x with ⟨i, rfl⟩ | ⟨e, rfl⟩
  · exact absurd hx (Gen.msg_not_mem_allEdges _ i)
  · rw [mem_union, Gen.edge_mem_star, Gen.edge_mem_star]
    show (k2mSrc m e = 0 ∨ _) ∨ (k2mSrc m e = 1 ∨ _)
    unfold k2mSrc
    split
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)

theorem allEdges_sub_mids :
    (K m S).allEdges ⊆ (univ : Finset (Fin m)).biUnion (fun j => (K m S).star j.succ.succ) := by
  intro x hx
  rcases Gen.idx_cases _ x with ⟨i, rfl⟩ | ⟨e, rfl⟩
  · exact absurd hx (Gen.msg_not_mem_allEdges _ i)
  · have he : e.val < 2 * m := e.isLt
    rw [mem_biUnion]
    refine ⟨⟨e.val % m, Nat.mod_lt _ (by omega)⟩, mem_univ _, ?_⟩
    rw [Gen.edge_mem_star]
    right
    ext
    rw [dst_val]
    simp

theorem hub0_sub : (K m S).star 0 ⊆ (univ : Finset (Fin m)).biUnion
    (fun j => {(K m S).edgeIdx (⟨j, by have := j.isLt; omega⟩ : Fin (2 * m))}) := by
  intro x hx
  rcases Gen.idx_cases _ x with ⟨i, rfl⟩ | ⟨e, rfl⟩
  · exact absurd hx (Gen.msg_not_mem_star _ _ i)
  · rw [Gen.edge_mem_star] at hx
    have hlt : e.val < m := by
      rcases hx with hx | hx
      · have := congrArg Fin.val hx
        rw [src_val] at this
        simp only [Fin.val_zero] at this
        split_ifs at this with h1 <;> omega
      · have := congrArg Fin.val hx
        rw [dst_val] at this
        simp only [Fin.val_zero] at this
        omega
    rw [mem_biUnion]
    exact ⟨⟨e.val, hlt⟩, mem_univ _, by rw [mem_singleton, Gen.edgeIdx_inj]⟩

variable {q D r : ℕ} {h : Finset (Fin ((K m S).a + (K m S).b)) → ℝ}

theorem edge_sum_le (hP : (K m S).ProfileProps q D r h) :
    ∑ e : Fin (2 * m), h {(K m S).edgeIdx e} ≤ 2 * m * log2 D := by
  calc ∑ e : Fin (2 * m), h {(K m S).edgeIdx e} ≤ ∑ _e : Fin (2 * m), log2 D :=
        sum_le_sum (fun e _ => hP.edgeCap e)
    _ = 2 * m * log2 D := by simp

theorem mids_le_edges (hP : (K m S).ProfileProps q D r h) :
    ∑ j : Fin m, h ((K m S).star j.succ.succ) ≤ ∑ e : Fin (2 * m), h {(K m S).edgeIdx e} := by
  rw [sum_edges (fun e => h {(K m S).edgeIdx e})]
  refine sum_le_sum (fun j _ => ?_)
  refine (pm_mono hP.poly (star_mid_sub j)).trans ?_
  rw [insert_eq]
  exact pm_subadd hP.poly _ _

theorem gap_eq :
    (K m S).gap h = h ((K m S).star 0) + h ((K m S).star 1) +
      ∑ j : Fin m, h ((K m S).star j.succ.succ) - h (K m S).allEdges -
      ∑ e : Fin (2 * m), h {(K m S).edgeIdx e} := by
  unfold Net.gap
  rw [sum_verts (fun v => h ((K m S).star v))]

/-- Chain rule over the middle stars, with a common function `Y` of every middle star. -/
theorem mid_chain (hP : (K m S).ProfileProps q D r h) (Y : Finset (Fin ((K m S).a + (K m S).b)))
    (hY : ∀ j : Fin m, Fn h Y ((K m S).star j.succ.succ)) :
    h (K m S).allEdges + ((m : ℝ) - 1) * h Y ≤ ∑ j : Fin m, h ((K m S).star j.succ.succ) := by
  have h1 := chain hP.poly (univ : Finset (Fin m)) (fun j => (K m S).star j.succ.succ) Y
    (fun j _ => hY j)
  have h2 := pm_mono hP.poly (allEdges_sub_mids (S := S))
  rw [card_univ, Fintype.card_fin] at h1
  linarith

/-- A common function of both hub stars is bounded by `I(T₀;T₁)`. -/
theorem hub_common (hP : (K m S).ProfileProps q D r h) (Y : Finset (Fin ((K m S).a + (K m S).b)))
    (h0 : Fn h Y ((K m S).star 0)) (h1 : Fn h Y ((K m S).star 1)) :
    h Y ≤ h ((K m S).star 0) + h ((K m S).star 1) - h (K m S).allEdges := by
  have := common_info hP.poly h0 h1
  have := pm_mono hP.poly (allEdges_sub_hubs (S := S))
  linarith

end K2m

/-! ### `Q_m` -/

section QNetSec

variable {m : ℕ} {q D r : ℕ} {h : Finset (Fin ((QNet m).a + (QNet m).b)) → ℝ}

/-- Indices of the two halves of the common label in `Q_m`. -/
def qB (m : ℕ) : Finset (Fin m) := univ.filter (fun i => ¬ (i.val + 2 < m))

theorem qB_card (hm : 2 ≤ m) : (qB m).card = 2 := by
  have : qB m = {⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩} := by
    ext i; simp only [qB, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
    have := i.isLt; omega
  rw [this, card_pair]; simp only [ne_eq, Fin.ext_iff]; omega

theorem qB_compl_card (hm : 2 ≤ m) : (qB m)ᶜ.card = m - 2 := by
  rw [card_compl, Fintype.card_fin, qB_card hm]

theorem qnet_ne : ∀ i, ((QNet m).sees i).Nonempty := by
  intro i
  have hi_lt : i.val < m := i.isLt
  dsimp [QNet]
  by_cases hi : i.val + 2 < m
  · exact ⟨0, by simp [hi]⟩
  · exact ⟨⟨2, by omega⟩, by simp [hi]⟩

theorem qnet_fnB (hm : 3 ≤ m) (hP : (QNet m).ProfileProps q D r h) (j : Fin m) :
    Fn h ((qB m).image (QNet m).msgIdx) ((QNet m).star j.succ.succ) := by
  refine Gen.fn_of_markov hP qnet_ne (fun e => noloop e) _ _ (fun i hi => ?_)
  dsimp [QNet] at *
  have hi' : ¬ (i.val + 2 < m) := by simpa [qB] using hi
  refine ⟨by simp [hi'], ⟨if j.val = 0 then 3 else 2, by split <;> omega⟩, ?_, ?_⟩
  · intro hw
    have := congrArg Fin.val hw
    simp only [Fin.val_succ] at this
    split at this <;> omega
  · simp only [hi', if_false, mem_filter, mem_univ, true_and]
    split <;> omega

theorem qnet_fnA (hP : (QNet m).ProfileProps q D r h) (v : Fin (m + 2)) (hv : v = 0 ∨ v = 1) :
    Fn h ((qB m)ᶜ.image (QNet m).msgIdx) ((QNet m).star v) := by
  refine Gen.fn_of_markov hP qnet_ne (fun e => noloop e) _ _ (fun i hi => ?_)
  dsimp [QNet] at *
  have hi' : i.val + 2 < m := by simpa [qB] using hi
  rcases hv with rfl | rfl
  · exact ⟨by simp [hi'], 1, by simp [Fin.ext_iff], by simp [hi']⟩
  · exact ⟨by simp [hi'], 0, by simp [Fin.ext_iff], by simp [hi']⟩

theorem qnet_bounds (hm : 3 ≤ m) (hP : (QNet m).ProfileProps q D r h) :
    (3 * (m : ℝ) - 2) * log2 q - m * log2 r ≤ ∑ j : Fin m, h ((QNet m).star j.succ.succ) ∧
    ((m : ℝ) - 2) * log2 q - log2 r ≤
      h ((QNet m).star 0) + h ((QNet m).star 1) - h (QNet m).allEdges := by
  have hp := hP.poly
  have hB := Gen.msg_lower hP (qB m)
  have hA := Gen.msg_lower hP (qB m)ᶜ
  rw [qB_card (by omega)] at hB
  rw [qB_compl_card (by omega), Nat.cast_sub (by omega)] at hA
  have fA0 := qnet_fnA hP 0 (Or.inl rfl)
  have fA1 := qnet_fnA hP 1 (Or.inr rfl)
  have fB0 := qnet_fnB hm hP ⟨0, by omega⟩
  have hmsg : h (QNet m).allMsgs ≤ h (QNet m).allEdges := by
    rw [Gen.allMsgs_eq _ (qB m)]
    exact fn_le hp (fn_union hp (fn_mono hp fB0 (Gen.star_subset_allEdges _ _))
      (fn_mono hp fA0 (Gen.star_subset_allEdges _ _)))
  have hJ : (m : ℝ) * log2 q - log2 r ≤ h (QNet m).allMsgs := hP.msgJoint
  have hch : h (QNet m).allEdges + ((m : ℝ) - 1) * h ((qB m).image (QNet m).msgIdx) ≤
      ∑ j : Fin m, h ((QNet m).star j.succ.succ) :=
    mid_chain (S := (QNet m).sees) hP _ (qnet_fnB hm hP)
  have hhub : h ((qB m)ᶜ.image (QNet m).msgIdx) ≤
      h ((QNet m).star 0) + h ((QNet m).star 1) - h (QNet m).allEdges :=
    hub_common (S := (QNet m).sees) hP _ fA0 fA1
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmul := mul_le_mul_of_nonneg_left hB hm1
  push_cast at hA hB hmul
  constructor
  · nlinarith
  · linarith

theorem qnet_decode (hm : 3 ≤ m) (hP : (QNet m).ProfileProps q D r h) :
    (3 * (m : ℝ) - 2) * log2 q ≤ 2 * m * log2 D + m * log2 r := by
  have h1 := (qnet_bounds hm hP).1
  have h2 : ∑ j : Fin m, h ((QNet m).star j.succ.succ) ≤
      ∑ e : Fin (2 * m), h {(QNet m).edgeIdx e} := mids_le_edges (S := (QNet m).sees) hP
  have h3 : ∑ e : Fin (2 * m), h {(QNet m).edgeIdx e} ≤ 2 * m * log2 D :=
    edge_sum_le (S := (QNet m).sees) hP
  linarith

theorem qnet_gap (hm : 3 ≤ m) (hP : (QNet m).ProfileProps q D r h) :
    (4 * (m : ℝ) - 4) * log2 q - 2 * m * log2 D - (m + 1) * log2 r ≤ (QNet m).gap h := by
  obtain ⟨h1, h2⟩ := qnet_bounds hm hP
  have h3 : ∑ e : Fin (2 * m), h {(QNet m).edgeIdx e} ≤ 2 * m * log2 D :=
    edge_sum_le (S := (QNet m).sees) hP
  have hg : (QNet m).gap h = h ((QNet m).star 0) + h ((QNet m).star 1) +
      ∑ j : Fin m, h ((QNet m).star j.succ.succ) - h (QNet m).allEdges -
      ∑ e : Fin (2 * m), h {(QNet m).edgeIdx e} := gap_eq (S := (QNet m).sees)
  rw [hg]
  linarith

theorem qnet_coset (hm : 3 ≤ m) (hP : (QNet m).ProfileProps q D r h) (hB : (QNet m).Bethe h) :
    (4 * (m : ℝ) - 4) * log2 q ≤ 2 * m * log2 D + (m + 1) * log2 r := by
  have h1 := qnet_gap hm hP
  have h2 : (QNet m).gap h ≤ 0 := by unfold Net.Bethe at hB; unfold Net.gap; linarith
  linarith

end QNetSec

/-! ### `H_m` -/

section HNetSec

variable {m : ℕ} {q D r : ℕ} {h : Finset (Fin ((HNet m).a + (HNet m).b)) → ℝ}

/-- Index of the all-party message in `H_m`. -/
def hB (m : ℕ) : Finset (Fin m) := univ.filter (fun i => ¬ (i.val + 1 < m))

theorem hB_card (hm : 1 ≤ m) : (hB m).card = 1 := by
  have : hB m = {⟨m - 1, by omega⟩} := by
    ext i; simp only [hB, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
    have := i.isLt; omega
  rw [this, card_singleton]

theorem hnet_ne : ∀ i, ((HNet m).sees i).Nonempty := by
  intro i
  by_cases hi : i.val + 1 < m
  · exact ⟨0, by simp [hi]⟩
  · exact ⟨0, by simp [hi]⟩

theorem hnet_fnB (hP : (HNet m).ProfileProps q D r h) (j : Fin m) :
    Fn h ((hB m).image (HNet m).msgIdx) ((HNet m).star j.succ.succ) := by
  refine Gen.fn_of_markov hP hnet_ne (fun e => noloop e) _ _ (fun i hi => ?_)
  have hi' : ¬ (i.val + 1 < m) := by simpa [hB] using hi
  refine ⟨by simp [hi'], 0, ?_, by simp [hi']⟩
  intro hw
  have := congrArg Fin.val hw
  simp only [Fin.val_succ, Fin.val_zero] at this
  omega

theorem hnet_fnAll (hP : (HNet m).ProfileProps q D r h) (v : Fin (m + 2)) (hv : v = 0 ∨ v = 1) :
    Fn h (HNet m).allMsgs ((HNet m).star v) := by
  refine Gen.fn_of_markov hP hnet_ne (fun e => noloop e) _ _ (fun i _ => ?_)
  by_cases hi : i.val + 1 < m
  · rcases hv with rfl | rfl
    · exact ⟨by simp [hi], 1, by simp [Fin.ext_iff], by simp [hi]⟩
    · exact ⟨by simp [hi], 0, by simp [Fin.ext_iff], by simp [hi]⟩
  · rcases hv with rfl | rfl
    · exact ⟨by simp [hi], 1, by simp [Fin.ext_iff], by simp [hi]⟩
    · exact ⟨by simp [hi], 0, by simp [Fin.ext_iff], by simp [hi]⟩

theorem hnet_gap (hm : 3 ≤ m) (hP : (HNet m).ProfileProps q D r h) :
    (3 * (m : ℝ) - 1) * log2 q - 2 * m * log2 D - (m + 1) * log2 r ≤ (HNet m).gap h := by
  have hp := hP.poly
  have hBl := Gen.msg_lower hP (hB m)
  rw [hB_card (by omega)] at hBl
  have f0 := hnet_fnAll hP 0 (Or.inl rfl)
  have f1 := hnet_fnAll hP 1 (Or.inr rfl)
  have hmsg : h (HNet m).allMsgs ≤ h (HNet m).allEdges :=
    fn_le hp (fn_mono hp f0 (Gen.star_subset_allEdges _ _))
  have hJ : (m : ℝ) * log2 q - log2 r ≤ h (HNet m).allMsgs := hP.msgJoint
  have hch : h (HNet m).allEdges + ((m : ℝ) - 1) * h ((hB m).image (HNet m).msgIdx) ≤
      ∑ j : Fin m, h ((HNet m).star j.succ.succ) :=
    mid_chain (S := (HNet m).sees) hP _ (hnet_fnB hP)
  have hhub : h (HNet m).allMsgs ≤
      h ((HNet m).star 0) + h ((HNet m).star 1) - h (HNet m).allEdges :=
    hub_common (S := (HNet m).sees) hP _ f0 f1
  have h3 : ∑ e : Fin (2 * m), h {(HNet m).edgeIdx e} ≤ 2 * m * log2 D :=
    edge_sum_le (S := (HNet m).sees) hP
  have hg : (HNet m).gap h = h ((HNet m).star 0) + h ((HNet m).star 1) +
      ∑ j : Fin m, h ((HNet m).star j.succ.succ) - h (HNet m).allEdges -
      ∑ e : Fin (2 * m), h {(HNet m).edgeIdx e} := gap_eq (S := (HNet m).sees)
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hmul := mul_le_mul_of_nonneg_left hBl hm1
  push_cast at hBl hmul
  rw [hg]
  nlinarith

theorem hnet_coset (hm : 3 ≤ m) (hP : (HNet m).ProfileProps q D r h) (hB : (HNet m).Bethe h) :
    (3 * (m : ℝ) - 1) * log2 q ≤ 2 * m * log2 D + (m + 1) * log2 r := by
  have h1 := hnet_gap hm hP
  have h2 : (HNet m).gap h ≤ 0 := by unfold Net.Bethe at hB; unfold Net.gap; linarith
  linarith

/-- Cut-set bound at hub `0` of `H_m`. -/
theorem hnet_cut (hP : (HNet m).ProfileProps q D r h) :
    (m : ℝ) * log2 q ≤ m * log2 D + log2 r := by
  have hp := hP.poly
  have h1 := fn_le hp (hnet_fnAll hP 0 (Or.inl rfl))
  have h2 : h ((HNet m).star 0) ≤ m * log2 D := by
    refine (pm_mono hp (hub0_sub (S := (HNet m).sees))).trans
      ((pm_subadd_biUnion hp _ _).trans ?_)
    calc ∑ j : Fin m, h {(HNet m).edgeIdx (⟨j, by have := j.isLt; omega⟩ : Fin (2 * m))}
        ≤ ∑ _j : Fin m, log2 D := sum_le_sum (fun j _ => hP.edgeCap _)
      _ = m * log2 D := by simp
  have hJ : (m : ℝ) * log2 q - log2 r ≤ h (HNet m).allMsgs := hP.msgJoint
  linarith

end HNetSec

end InfoTheory.PaperProofs.HeraldedNetworkCoding.KTwoM
