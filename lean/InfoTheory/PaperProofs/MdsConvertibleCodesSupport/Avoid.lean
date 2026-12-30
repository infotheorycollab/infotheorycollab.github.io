module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sort
public import InfoTheory.PaperProofs.MdsConvertibleCodesSupport.Promotion
public import Mathlib.Data.Finset.Prod

@[expose] public section
noncomputable section

/-! A finite-field avoidance lemma for simultaneous rank completions. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {K V ι : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]

omit [Fintype K] in
/-- A line meeting a subspace twice has both its origin and its
direction in that subspace. -/
private theorem secant (B : Submodule K V) {x y : V} {a b : K}
    (ha : x + a • y ∈ B) (hb : x + b • y ∈ B) (hne : a ≠ b) :
    x ∈ B ∧ y ∈ B := by
  have h : (a-b) • y ∈ B := by
    rw [sub_smul]
    simpa using B.sub_mem ha hb
  have hy : y ∈ B := by
    have ht := B.smul_mem (a-b)⁻¹ h
    rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at ht
  exact ⟨by simpa using B.sub_mem ha (B.smul_mem a hy), hy⟩

theorem avoid (A : Submodule K V) (B : ι → Submodule K V) (s : Finset ι)
    (hq : s.card < Fintype.card K) (hp : ∀ i ∈ s, ¬ A ≤ B i) :
    ∃ x ∈ A, ∀ i ∈ s, x ∉ B i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,A.zero_mem, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨x,hx,h⟩ := ih (by rw [card_insert_of_notMem hj] at hq; omega)
      (fun i hi => hp i (mem_insert_of_mem hi))
    obtain ⟨y,hy,hn⟩ := Set.not_subset.mp
      (show ¬ (A : Set V) ⊆ B j from hp j (mem_insert_self _ _))
    by_contra! hbad
    have bad (a : K) : ∃ i : ↥(insert j s), x + a • y ∈ B i := by
      obtain ⟨i,hi,hmem⟩ := hbad _ (A.add_mem hx (A.smul_mem a hy))
      exact ⟨⟨i,hi⟩,hmem⟩
    choose φ hφ using bad
    have hinj : Function.Injective φ := by
      intro a b hab
      by_contra hne
      have hb := hφ b
      rw [← hab] at hb
      obtain ⟨hx',hy'⟩ := secant _ (hφ a) hb hne
      rcases mem_insert.mp (φ a).property with he | hi
      · rw [he] at hy'
        exact hn hy'
      exact h _ hi hx'
    exact (not_le.mpr hq) (by simpa using Fintype.card_le_of_injective φ hinj)

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Choose a tuple of linear forms in a common admissible space.
Each test sees an arbitrary subset of the tuple on top of its own
pre-existing side information. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Module

variable {K V ι L : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Module.Finite K V] [Fintype ι] [DecidableEq L]

def rows (K : Type) [Field K] [Module K V] (x : L → V) (s : Finset L) :=
  Submodule.span K (x '' ↑s)

omit [DecidableEq L] [Fintype K] [Module.Finite K V] in
theorem rows_le {A : Submodule K V} {x : L → V} (s : Finset L) (hx : ∀ l, x l ∈ A) :
    rows K x s ≤ A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,_,rfl⟩
  exact hx l

omit [Fintype K] in
theorem mono_dim {A B : Submodule K V} (h : A ≤ B) : finrank K A ≤ finrank K B := by
  rcases h.eq_or_lt with he | hl
  · exact le_of_eq (by rw [he])
  · exact (Submodule.finrank_lt_finrank_of_lt hl).le

theorem choose_rows (A : Submodule K V) (B : ι → Submodule K V) (S : ι → Finset L)
    (hq : Fintype.card ι < Fintype.card K) (t : Finset L) :
    ∃ x : L → V, (∀ l, x l ∈ A) ∧
      ∀ i, min (finrank K (B i ⊔ A : Submodule K V))
        (finrank K (B i) + (t ∩ S i).card) ≤
          finrank K (B i ⊔ rows K x (t ∩ S i) : Submodule K V) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => A.zero_mem, ?_⟩
    intro i
    rw [Finset.empty_inter,card_empty,add_zero]
    exact (min_le_right _ _).trans (mono_dim le_sup_left)
  | @insert l t ht ih =>
    obtain ⟨x,hx,h⟩ := ih
    let D (i : ι) := B i ⊔ rows K x (t ∩ S i)
    let T := univ.filter fun i => ¬ A ≤ D i
    obtain ⟨v,hv,hn⟩ := avoid A D T ((card_le_univ T).trans_lt hq)
      (fun i hi => (mem_filter.mp hi).2)
    let y := Function.update x l v
    refine ⟨y, ?_, ?_⟩
    · intro z
      by_cases he : z = l
      · simp [y,he,hv]
      · simp [y,he,hx z]
    intro i
    have he : rows K y (t ∩ S i) = rows K x (t ∩ S i) := by
      apply congrArg (Submodule.span K)
      apply Set.image_congr
      intro z hz
      exact Function.update_of_ne (show z ≠ l from fun h => ht (h ▸ (mem_inter.mp hz).1)) ..
    by_cases hi : l ∈ S i
    · have hset : (insert l t ∩ S i) = insert l (t ∩ S i) := by
        ext z
        by_cases hz : z = l <;> simp [hz,hi]
      have hnew : rows K y (insert l (t ∩ S i)) =
          rows K x (t ∩ S i) ⊔ Submodule.span K {v} := by
        rw [← he]
        unfold rows
        rw [coe_insert,Set.image_insert_eq,Submodule.span_insert,sup_comm]
        simp [y]
      rw [hset,hnew,← sup_assoc,card_insert_of_notMem (by simp [ht])]
      by_cases hle : A ≤ D i
      · refine (min_le_left _ _).trans (mono_dim ?_)
        exact (sup_le (show B i ≤ D i from le_sup_left) hle).trans le_sup_left
      have hnv := hn i (mem_filter.mpr ⟨mem_univ _,hle⟩)
      rw [Submodule.finrank_sup_span_singleton hnv]
      have hh := h i
      unfold D
      omega
    · have hset : (insert l t ∩ S i) = t ∩ S i := by
        ext z
        by_cases hz : z = l <;> simp [hz,hi]
      rw [hset,he]
      exact h i

theorem choose_all [Fintype L] (A : Submodule K V) (B : ι → Submodule K V) (S : ι → Finset L)
    (hq : Fintype.card ι < Fintype.card K) :
    ∃ x : L → V, (∀ l, x l ∈ A) ∧
      ∀ i, min (finrank K (B i ⊔ A : Submodule K V)) (finrank K (B i) + (S i).card) ≤
        finrank K (B i ⊔ rows K x (S i) : Submodule K V) := by
  obtain ⟨x,hx,h⟩ := choose_rows A B S hq univ
  refine ⟨x,hx,fun i => ?_⟩
  have hi := h i
  rwa [Finset.univ_inter] at hi

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Generic-mixing construction. All vectors here are linear forms on
the source messages. No polynomial degree bounds are needed to choose
the mixing coefficients or the unread rows. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Module

variable {K V ι L H : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Module.Finite K V] [Fintype ι] [DecidableEq L] [Fintype L] [DecidableEq H] [Fintype H]

omit [Fintype K] in
theorem same_dim {A B : Submodule K V} (h : A ≤ B)
    (hd : finrank K B ≤ finrank K A) : A = B :=
  h.eq_or_lt.resolve_right fun hl => hd.not_gt (Submodule.finrank_lt_finrank_of_lt hl)

omit [Fintype K] [DecidableEq L] [Fintype L] [Module.Finite K V] in
theorem rows_dim (K : Type) [Field K] [Module K V] (x : L → V) (s : Finset L) :
    finrank K (rows K x s) ≤ s.card := by
  classical
  unfold rows
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card _).trans card_image_le

/-- Q is the required payload, W the available side information.
E i is the space of surviving systematic forms in pattern i. S i
and T i are respectively that pattern's read and unread surviving slots. -/
theorem complete (W Q : Submodule K V) (E : ι → Submodule K V)
    (S : ι → Finset L) (T : ι → Finset H) (pad : ℕ)
    (hq : Fintype.card ι + 1 < Fintype.card K)
    (hroom : finrank K (W ⊔ Q : Submodule K V) + pad ≤ finrank K W + Fintype.card L)
    (hslots : ∀ i, finrank K V ≤ finrank K (E i) + (S i).card + (T i).card)
    (hpayload : ∀ i, finrank K V ≤
      finrank K (E i ⊔ (W ⊔ Q) : Submodule K V) + pad + (T i).card) :
    ∃ (x : L → V) (y : H → V), Q ≤ W ⊔ rows K x univ ∧
      ∀ i, (E i ⊔ rows K x (S i) ⊔ rows K y (T i) : Submodule K V) = ⊤ := by
  classical
  have hq' : Fintype.card ι < Fintype.card K := by omega
  obtain ⟨z,_,hz⟩ := choose_all (⊤ : Submodule K V) (fun i => E i ⊔ (W ⊔ Q))
    (fun _ => (univ : Finset (Fin pad))) hq'
  let A := (W ⊔ Q) ⊔ rows K z univ
  have hsize : finrank K A ≤ finrank K W + Fintype.card L := by
    have hd := rows_dim K z univ
    rw [card_univ,Fintype.card_fin] at hd
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      ((Nat.add_le_add_left hd _).trans hroom)
  have hA (i : ι) : finrank K V ≤ finrank K (E i ⊔ A : Submodule K V) + (T i).card := by
    have hi := hz i
    rw [sup_top_eq,finrank_top,card_univ,Fintype.card_fin] at hi
    unfold A
    rw [← sup_assoc]
    have := hpayload i
    omega
  let B : Option ι → Submodule K V := fun o => Option.elim o W E
  let R : Option ι → Finset L := fun o => Option.elim o univ S
  obtain ⟨x,hx,h⟩ := choose_all A B R (by rwa [Fintype.card_option])
  have hs : (W ⊔ rows K x univ : Submodule K V) = A := by
    have hw : W ≤ A := le_sup_left.trans le_sup_left
    apply same_dim (sup_le hw (rows_le _ hx))
    have hnone := h none
    change min (finrank K (W ⊔ A : Submodule K V)) (finrank K W + (univ : Finset L).card) ≤
      finrank K (W ⊔ rows K x univ : Submodule K V) at hnone
    rwa [sup_eq_right.mpr hw,card_univ,min_eq_left hsize] at hnone
  obtain ⟨y,_,hy⟩ := choose_all (⊤ : Submodule K V) (fun i => E i ⊔ rows K x (S i)) T hq'
  refine ⟨x,y,by rw [hs]; exact le_sup_right.trans le_sup_left,?_⟩
  intro i
  have h' : min (finrank K (E i ⊔ A : Submodule K V)) (finrank K (E i) + (S i).card) ≤
      finrank K (E i ⊔ rows K x (S i) : Submodule K V) := h (some i)
  apply same_dim le_top
  have hh := hy i
  rw [sup_top_eq,finrank_top] at hh
  rw [finrank_top]
  have := hslots i
  have := hA i
  omega

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Geometric parity matrices with simultaneous nonzero square minors. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Polynomial

variable {t : ℕ} {a b : Fin t → ℕ}

theorem degree_gap (ha : StrictMono a) (hb : StrictMono b)
    (σ : Equiv.Perm (Fin t)) (hne : σ ≠ 1) :
    ∑ i, a (σ i) * b i < ∑ i, a i * b i := by
  have hm : Monovary a b := fun _ _ h => (ha (hb.lt_iff_lt.mp h)).le
  apply hm.sum_comp_perm_mul_lt_sum_mul_iff.mpr
  intro hs
  have hσ : StrictMono σ := by
    intro i j hij
    exact lt_of_le_of_ne (ha.le_iff_le.mp (hs (hb hij))) (σ.injective.ne hij.ne)
  exact hne (Equiv.ext fun i => congrFun hσ.eq_id i)

variable (K : Type) [Field K]

def minorPoly (a b : Fin t → ℕ) : K[X] :=
  (Matrix.of (fun i j => (X : K[X]) ^ (a i * b j))).det

theorem minor_info (ha : StrictMono a) (hb : StrictMono b) :
    minorPoly K a b ≠ 0 ∧ (minorPoly K a b).natDegree ≤ ∑ i, a i * b i := by
  let d := ∑ i, a i * b i
  have hm : Monovary a b := fun _ _ h => (ha (hb.lt_iff_lt.mp h)).le
  unfold minorPoly
  rw [Matrix.det_apply]
  simp only [Matrix.of_apply, prod_pow_eq_pow_sum]
  constructor
  · intro he
    have hc := congrArg (fun p : K[X] => p.coeff d) he
    rw [← lcoeff_apply, map_sum, sum_eq_single (1 : Equiv.Perm (Fin t))] at hc
    · simp [d] at hc
    · intro σ _ hne
      have hs : ∑ i, a (σ i) * b i ≠ d := (degree_gap ha hb σ hne).ne
      simp [coeff_X_pow,Ne.symm hs]
    · simp
  · apply natDegree_sum_le_of_forall_le
    intro σ _
    exact (natDegree_smul_le _ _).trans (by rw [natDegree_X_pow]; exact hm.sum_comp_perm_mul_le_sum_mul)

abbrev Minor (r k : ℕ) := Σ n : Fin (r+1),
  {u : Fin n.val → Fin r // StrictMono u} × {v : Fin n.val → Fin k // StrictMono v}

variable {r k : ℕ}

def Minor.left (z : Minor r k) := fun i => (z.2.1.val i).val
def Minor.right (z : Minor r k) := fun i => (z.2.2.val i).val

def fieldBound (r k : ℕ) : ℕ := by
  classical
  exact 1 + ∑ z : Minor r k, ∑ i, z.left i * z.right i

def Good (r k : ℕ) (x : K) := x ≠ 0 ∧
  ∀ (n : ℕ), n ≤ r → ∀ (u : Fin n → Fin r) (v : Fin n → Fin k),
    StrictMono u → StrictMono v →
      (Matrix.of fun i j => x ^ ((u i).val * (v j).val)).det ≠ 0

theorem geometric [Fintype K] (hq : fieldBound r k < Fintype.card K) :
    ∃ x : K, Good K r k x := by
  classical
  let p (z : Minor r k) := minorPoly K z.left z.right
  have hinfo (z : Minor r k) : p z ≠ 0 ∧ (p z).natDegree ≤ ∑ i, z.left i * z.right i :=
    minor_info K (fun _ _ h => z.2.1.property h) (fun _ _ h => z.2.2.property h)
  let P := X * ∏ z, p z
  have hne : P ≠ 0 := mul_ne_zero X_ne_zero
    (prod_ne_zero_iff.mpr fun z _ => (hinfo z).1)
  have hd : P.natDegree ≤ fieldBound r k := by
    refine natDegree_mul_le.trans (add_le_add natDegree_X.le ?_)
    exact (natDegree_prod_le _ _).trans (sum_le_sum fun z _ => (hinfo z).2)
  obtain ⟨x,hx⟩ := exists_eval_ne_zero_of_natDegree_lt_card P hne
    (by simpa only [Cardinal.mk_fintype,Nat.cast_lt] using hd.trans_lt hq)
  unfold P at hx
  rw [eval_mul,eval_X,eval_prod] at hx
  refine ⟨x,left_ne_zero_of_mul hx,?_⟩
  intro n hn u v hu hv
  let z : Minor r k := ⟨⟨n,Nat.lt_succ_of_le hn⟩,⟨u,hu⟩,⟨v,hv⟩⟩
  have h := prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) z (mem_univ _)
  let M := Matrix.of (fun i j => (X : K[X]) ^ ((u i).val * (v j).val))
  change (evalRingHom x) M.det ≠ 0 at h
  rw [RingHom.map_det] at h
  have he : (evalRingHom x).mapMatrix M = Matrix.of (fun i j => x ^ ((u i).val * (v j).val)) := by
    ext; simp [M]
  rwa [he] at h

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Local coordinate ranks for systematic geometric parity. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Module

variable {K : Type} [Field K] {x : K} {k f u : ℕ}

def restrict (K : Type) [Field K] (S : Finset (Fin u)) :
    (Fin u → K) →ₗ[K] (↥S → K) where
  toFun v i := v i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forms supported on the unerased systematic symbols. -/
def known (K : Type) [Field K] (S : Finset (Fin u)) := LinearMap.ker (restrict K S)

def parity (x : K) (u : ℕ) (i : Fin f) (j : Fin u) := x ^ (i.val * j.val)

theorem known_rank (K : Type) [Field K] (S : Finset (Fin u)) :
    u ≤ finrank K (known K S) + S.card := by
  have h := (restrict K S).finrank_range_add_finrank_ker
  have hd := (LinearMap.range (restrict K S)).finrank_le
  rw [finrank_pi,Fintype.card_fin] at h
  rw [finrank_pi,Fintype.card_coe] at hd
  unfold known
  omega

theorem parity_rank (hx : Good K f k x) (hu : u ≤ k) (S : Finset (Fin u))
    (A : Finset (Fin f)) :
    finrank K (known K S) + min S.card A.card ≤
      finrank K (known K S ⊔ rows K (parity x u) A : Submodule K (Fin u → K)) := by
  let t := min S.card A.card
  let a : Fin t ↪o Fin f := A.orderEmbOfCardLe (min_le_right _ _)
  let b : Fin t ↪o Fin u := S.orderEmbOfCardLe (min_le_left _ _)
  let v (i : Fin t) := parity x u (a i)
  let r : (Fin u → K) →ₗ[K] (Fin t → K) :=
    { toFun := fun y i => y (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ht : t ≤ f := (min_le_right _ _).trans (by simpa using card_le_univ A)
  have hdet := hx.2 t ht a (fun i => Fin.castLE hu (b i))
    a.strictMono (fun _ _ h => b.strictMono h)
  have hi : LinearIndependent K (r ∘ v) := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  let D := Submodule.span K (Set.range v)
  have hd : finrank K D = t := by
    rw [show D = Submodule.span K (Set.range v) from rfl,
      finrank_span_eq_card (LinearIndependent.of_comp r hi), Fintype.card_fin]
  have hk : known K S ≤ LinearMap.ker r := by
    intro y hy
    change restrict K S y = 0 at hy
    apply LinearMap.mem_ker.mpr
    funext i
    exact congrFun hy ⟨b i,S.orderEmbOfCardLe_mem _ i⟩
  have hdis : Disjoint (known K S) D := (Submodule.range_ker_disjoint hi).symm.mono_left hk
  have hle : D ≤ rows K (parity x u) A := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨a i,A.orderEmbOfCardLe_mem _ i,rfl⟩
  have he := Submodule.finrank_sup_add_finrank_inf_eq (known K S) D
  rw [hdis.eq_bot,finrank_bot,add_zero,hd] at he
  exact he.ge.trans (mono_dim (sup_le_sup_left hle _))

/-- Any k surviving rows of the systematic final encoder span all forms. -/
theorem final_mds (hx : Good K f k x) (S : Finset (Fin k)) (A : Finset (Fin f))
    (h : S.card ≤ A.card) :
    (known K S ⊔ rows K (parity x k) A : Submodule K (Fin k → K)) = ⊤ := by
  apply same_dim le_top
  rw [finrank_top,finrank_pi,Fintype.card_fin]
  have hh := parity_rank hx le_rfl S A
  rw [min_eq_left h] at hh
  exact (known_rank K S).trans hh

theorem translate (x : K) (offset j a : ℕ) :
    x ^ (a * (offset+j)) = x ^ (a*offset) * x ^ (a*j) := by rw [Nat.mul_add,pow_add]

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Integral form of the master polytope and the exact rank-budget
inequality needed for each erasure pattern. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset

variable {J : Type} [Fintype J] [DecidableEq J] {a r f D z : ℕ} {p u y : J → ℕ}

/-- D is the number of unmatched input nodes, z and y j the numbers
of unread symbols per node in the residual and matched groups. -/
structure Integral (r f D a z : ℕ) (u y : J → ℕ) : Prop where
  residual : z ≤ a
  hidden : ∀ j, y j ≤ a
  c0 : (r+D)*z + (∑ j, min (u j) f * y j) ≤ r*a
  me : ∀ c : J → ℕ, (∀ j, c j ≤ u j) → (∑ j, c j) ≤ r →
    (r - ∑ j, c j)*z + (∑ j, max (c j) (min (u j) f) * y j) ≤ r*a

theorem integral {d : ℝ} {h : J → ℝ} (F : Feasible r f p u d h)
    (hD : retired p u = D) (hz : d * a = z) (hy : ∀ j, h j * a = y j) :
    Integral r f D a z u y := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  refine ⟨Nat.cast_le (α := ℝ) |>.mp (hz ▸ mul_le_of_le_one_left ha F.base.2),
    fun j => Nat.cast_le (α := ℝ) |>.mp ((hy j) ▸ mul_le_of_le_one_left ha (F.box j).2),
    ?_, ?_⟩
  · have hc := mul_le_mul_of_nonneg_right F.c0 ha
    rw [hD,add_mul,sum_mul,mul_assoc,hz] at hc
    simp only [mul_assoc,hy] at hc
    exact_mod_cast hc
  intro c hc hs
  let T := univ.filter fun j => min (u j) f ≤ c j
  have ht : ∑ j ∈ T, c j ≤ r := (sum_le_sum_of_subset (subset_univ _)).trans hs
  have H := F.me T c (fun j _ => hc j) ht
  have hm : ((r - ∑ j ∈ T, c j : ℕ) : ℝ) * d +
      (∑ j ∈ T, (c j : ℝ) * h j) +
      (∑ j ∈ Tᶜ, (min (u j) f : ℕ) * h j) ≤ r := by
    rw [Nat.cast_sub ht, Nat.cast_sum]
    simp only [mul_sub,sum_sub_distrib,← sum_mul] at H
    linarith only [H]
  have hm' := mul_le_mul_of_nonneg_right hm ha
  rw [add_mul,add_mul,mul_assoc,hz,sum_mul,sum_mul] at hm'
  simp only [mul_assoc,hy] at hm'
  have hb : (r - ∑ j ∈ T, c j)*z + (∑ j ∈ T, c j * y j) +
      (∑ j ∈ Tᶜ, min (u j) f * y j) ≤ r*a := by exact_mod_cast hm'
  have he : (∑ j, max (c j) (min (u j) f) * y j) =
      (∑ j ∈ T, c j * y j) + (∑ j ∈ Tᶜ, min (u j) f * y j) := by
    rw [← sum_add_sum_compl T]
    refine congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) (sum_congr rfl fun j hj => ?_)
    · rw [max_eq_left (mem_filter.mp hj).2]
    · have h' := mem_compl.mp hj
      simp only [T,mem_filter,mem_univ,true_and,not_le] at h'
      rw [max_eq_right h'.le]
  rw [he,← add_assoc]
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (sum_le_sum_of_subset (subset_univ T)) _)) _) _) hb

namespace Integral

def pad (r f D a z : ℕ) (u y : J → ℕ) :=
  r*a - ((r+D)*z + (∑ j, min (u j) f * y j))

omit [DecidableEq J] in
theorem room (F : Integral r f D a z u y) :
    D*a + (∑ j, min (u j) f * y j) + pad r f D a z u y = (r+D)*(a-z) := by
  unfold pad
  rw [Nat.mul_sub,Nat.add_mul r D a]
  have := F.c0
  omega

omit [DecidableEq J] in
theorem rank_budget (F : Integral r f D a z u y) (c : J → ℕ) (hc : ∀ j, c j ≤ u j)
    (hs : (∑ j, c j) ≤ r) :
    (∑ j, (c j - min (c j) f) * y j) ≤ pad r f D a z u y + (D + ∑ j, c j)*z := by
  have he (j : J) : max (c j) (min (u j) f) = min (u j) f + (c j - min (c j) f) := by
    have := hc j
    omega
  have hm := F.me c hc hs
  simp only [he,add_mul,sum_add_distrib] at hm
  have hmul : (r+D)*z = (r-∑ j, c j)*z + (D + ∑ j, c j)*z := by
    rw [← Nat.add_mul]
    congr 1
    omega
  unfold pad
  omega

end Integral
end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! The space of forms on the source stripe is a product over the
unmatched message block, the hidden coordinates and the visible
coordinates. This splitting does not require any nonempty groups. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Module

variable {K : Type} [Field K] {J : Type} [Fintype J] {a D f : ℕ} {u y : J → ℕ}

def block {B : Type} {n : B → ℕ} (P : ∀ b, Submodule K (Fin (n b) → K)) :
    Submodule K (∀ b, Fin (n b) → K) where
  carrier := {x | ∀ b, x b ∈ P b}
  add_mem' := fun hx hy b => (P b).add_mem (hx b) (hy b)
  zero_mem' := fun b => (P b).zero_mem
  smul_mem' := fun c _ hx b => (P b).smul_mem c (hx b)

theorem block_sup {B : Type} {n : B → ℕ} (P Q : ∀ b, Submodule K (Fin (n b) → K)) :
    block P ⊔ block Q = block (fun b => P b ⊔ Q b) := by
  refine le_antisymm (sup_le (fun v hv b => Submodule.mem_sup_left (hv b))
    (fun v hv b => Submodule.mem_sup_right (hv b))) ?_
  intro x hx
  choose y hy z hz he using (fun b => Submodule.mem_sup.mp (hx b))
  exact Submodule.mem_sup.mpr ⟨y,hy,z,hz,funext he⟩

theorem block_dim {B : Type} [Fintype B] {n : B → ℕ}
    (P : ∀ b, Submodule K (Fin (n b) → K)) :
    finrank K (block P) = ∑ b, finrank K (P b) := by
  let e : block P ≃ₗ[K] (∀ b, P b) :=
    { toFun := fun x b => ⟨x.val b,x.property b⟩
      invFun := fun y => ⟨fun b => (y b).val, fun b => (y b).property⟩
      left_inv := by intro x; rfl
      right_inv := by intro y; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact e.finrank_eq.trans (finrank_pi_fintype K)

abbrev Index (a : ℕ) (y : J → ℕ) :=
  Option ((Σ j, Fin (y j)) ⊕ (Σ j, Fin (a-y j)))

def width (D a : ℕ) (u y : J → ℕ) : Index a y → ℕ
  | none => D*a
  | some (.inl t) => u t.1
  | some (.inr t) => u t.1

abbrev Forms (K : Type) (D a : ℕ) (u y : J → ℕ) :=
  ∀ b : Index a y, Fin (width D a u y b) → K

abbrev Local (K : Type) [Field K] (D a : ℕ) (u y : J → ℕ) :=
  ∀ b : Index a y, Submodule K (Fin (width D a u y b) → K)

def visible (K : Type) [Field K] (D a : ℕ) (u y : J → ℕ) : Local K D a u y
  | none => ⊥
  | some (.inl _) => ⊥
  | some (.inr _) => ⊤

def payload (x : K) (f D a : ℕ) (u y : J → ℕ) : Local K D a u y
  | none => ⊤
  | some (.inl t) => rows K (parity x (u t.1)) (univ : Finset (Fin f))
  | some (.inr _) => ⊥

def survives (K : Type) [Field K] (D a : ℕ) (u y : J → ℕ)
    (C : ∀ j, Finset (Fin (u j))) : Local K D a u y
  | none => ⊥
  | some (.inl t) => known K (C t.1)
  | some (.inr t) => known K (C t.1)

theorem sum_blocks (w : Index a y → ℕ) :
    ∑ b, w b = w none + ∑ j, ((∑ t : Fin (y j), w (some (.inl ⟨j,t⟩))) +
      (∑ t : Fin (a-y j), w (some (.inr ⟨j,t⟩)))) := by
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_sigma,Fintype.sum_sigma,
    sum_add_distrib]

theorem forms_dim (K : Type) [Field K] (D a : ℕ) (u y : J → ℕ) (hy : ∀ j, y j ≤ a) :
    finrank K (Forms K D a u y) = D*a + ∑ j, u j*a := by
  rw [finrank_pi_fintype]
  refine Eq.trans (b := ∑ b, width D a u y b) (sum_congr rfl fun b _ => ?_) ?_
  · exact (finrank_pi K).trans (Fintype.card_fin _)
  rw [sum_blocks]
  simp only [width,Fintype.card_fin,sum_const,card_univ,smul_eq_mul]
  refine congrArg (D*a + ·) (sum_congr rfl fun j _ => ?_)
  rw [← Nat.add_mul,Nat.add_sub_of_le (hy j),Nat.mul_comm]

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Bookkeeping of side information, payload and survivors. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Module

variable {K : Type} [Field K] {J : Type} [Fintype J] {a D f k : ℕ} {u y : J → ℕ}

def counts (a : ℕ) (y : J → ℕ) (n : ℕ) (b c : J → ℕ) : Index a y → ℕ
  | none => n
  | some (.inl t) => b t.1
  | some (.inr t) => c t.1

theorem count_sum (n : ℕ) (b c : J → ℕ) :
    ∑ t, counts a y n b c t = n + ∑ j, (b j*y j+c j*(a-y j)) := by
  rw [sum_blocks]
  simp only [counts,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact congrArg (n + ·) (sum_congr rfl fun j _ => by ring)

theorem block_cmp (P Q : Local K D a u y) (n : ℕ) (b c : J → ℕ)
    (h : ∀ t, finrank K (P t) ≤ finrank K (Q t) + counts a y n b c t) :
    finrank K (block P) ≤ finrank K (block Q) + (n + ∑ j, (b j*y j + c j*(a-y j))) := by
  rw [block_dim,block_dim,← count_sum,← sum_add_distrib]
  exact sum_le_sum fun t _ => h t

theorem block_deficit (P : Local K D a u y) (n : ℕ) (b c : J → ℕ)
    (h : ∀ t, width D a u y t ≤ finrank K (P t) + counts a y n b c t) :
    finrank K (Forms K D a u y) ≤ finrank K (block P) +
      (n + ∑ j, (b j*y j+c j*(a-y j))) := by
  rw [block_dim,← count_sum,← sum_add_distrib,finrank_pi_fintype]
  refine sum_le_sum fun t _ => ?_
  rw [finrank_pi,Fintype.card_fin]
  exact h t

theorem payload_dim (x : K) (f D a : ℕ) (u y : J → ℕ) :
    finrank K (block (visible K D a u y) ⊔ block (payload x f D a u y) :
      Submodule K (Forms K D a u y)) ≤ finrank K (block (visible K D a u y)) +
        (D*a + ∑ j, min (u j) f * y j) := by
  rw [block_sup]
  have h := block_cmp (fun t => visible K D a u y t ⊔ payload x f D a u y t)
    (visible K D a u y) (D*a) (fun j => min (u j) f) (fun _ => 0)
  simp only [zero_mul,add_zero] at h
  apply h
  rintro (_|(⟨j,t⟩|⟨j,t⟩))
  · change finrank K (⊥ ⊔ ⊤ : Submodule K (Fin (D*a) → K)) ≤
      finrank K (⊥ : Submodule K (Fin (D*a) → K)) + D*a
    rw [sup_top_eq,finrank_top,finrank_pi,Fintype.card_fin,finrank_bot]
    omega
  · let P := rows K (parity x (u j)) (univ : Finset (Fin f))
    change finrank K (⊥ ⊔ P : Submodule K (Fin (u j) → K)) ≤
      finrank K (⊥ : Submodule K (Fin (u j) → K)) + min (u j) f
    rw [bot_sup_eq,finrank_bot,zero_add]
    exact le_min (by simpa only [finrank_pi,Fintype.card_fin] using P.finrank_le)
      (by simpa only [card_univ,Fintype.card_fin] using rows_dim K (parity x (u j)) (univ : Finset (Fin f)))
  · change finrank K (⊤ ⊔ ⊥ : Submodule K (Fin (u j) → K)) ≤
      finrank K (⊤ : Submodule K (Fin (u j) → K)) + 0
    rw [sup_bot_eq,add_zero]

theorem survives_dim (K : Type) [Field K] (D : ℕ) (hy : ∀ j, y j ≤ a)
    (C : ∀ j, Finset (Fin (u j))) :
    finrank K (Forms K D a u y) ≤ finrank K (block (survives K D a u y C)) +
      (D + ∑ j, (C j).card)*a := by
  have he (j : J) : (C j).card * y j + (C j).card * (a-y j) = (C j).card * a := by
    rw [← Nat.mul_add,Nat.add_sub_of_le (hy j)]
  have h := block_deficit (survives K D a u y C) (D*a) (fun j => (C j).card)
    (fun j => (C j).card)
  simp only [he,← sum_mul,← add_mul] at h
  apply h
  rintro (_|(⟨j,t⟩|⟨j,t⟩))
  · exact Nat.le_add_left _ _
  · exact known_rank K (C j)
  · exact known_rank K (C j)

theorem residual_dim {x : K} (hx : Good K f k x) (hu : ∀ j, u j ≤ k) (D a : ℕ)
    (y : J → ℕ) (C : ∀ j, Finset (Fin (u j))) :
    finrank K (Forms K D a u y) ≤
      finrank K (block (survives K D a u y C) ⊔
        (block (visible K D a u y) ⊔ block (payload x f D a u y)) :
        Submodule K (Forms K D a u y)) + ∑ j, ((C j).card-min (C j).card f)*y j := by
  rw [block_sup,block_sup]
  have h := block_deficit (fun t => survives K D a u y C t ⊔
    (visible K D a u y t ⊔ payload x f D a u y t)) 0
    (fun j => (C j).card - min (C j).card f) (fun _ => 0)
  simp only [zero_mul,add_zero,zero_add] at h
  apply h
  rintro (_|(⟨j,t⟩|⟨j,t⟩))
  · change D*a ≤ finrank K (⊥ ⊔ (⊥ ⊔ ⊤) : Submodule K (Fin (D*a) → K)) + 0
    rw [sup_top_eq,sup_top_eq,finrank_top,finrank_pi,Fintype.card_fin,add_zero]
  · let P := rows K (parity x (u j)) (univ : Finset (Fin f))
    change u j ≤ finrank K (known K (C j) ⊔ (⊥ ⊔ P) : Submodule K (Fin (u j) → K)) +
      ((C j).card - min (C j).card f)
    rw [bot_sup_eq]
    have hh := parity_rank hx (hu j) (C j) univ
    rw [card_univ,Fintype.card_fin] at hh
    unfold P
    have := known_rank K (C j)
    omega
  · change u j ≤ finrank K (known K (C j) ⊔ (⊤ ⊔ ⊥) : Submodule K (Fin (u j) → K)) + 0
    rw [sup_bot_eq,sup_top_eq,finrank_top,finrank_pi,Fintype.card_fin,add_zero]

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! The single-row linear encoder. Matched nodes store systematic
symbols. Every other node has a fixed packet of read forms and a
fixed packet of unread forms. Every k-subset spans the entire dual
space and the prescribed reads span the required conversion forms. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Module

variable {K : Type} [Field K] [Fintype K] {J : Type} [Fintype J]
  {r a z D f k : ℕ} {u y : J → ℕ}

abbrev Pattern (r D : ℕ) (u : J → ℕ) :=
  {p : (∀ j, Finset (Fin (u j))) × Finset (Fin (r+D)) //
    (∑ j, (p.1 j).card) ≤ r ∧ p.2.card = D + ∑ j, (p.1 j).card}

instance patternFinite : Fintype (Pattern r D u) := by
  classical
  unfold Pattern
  infer_instance

abbrev Slots (r D n : ℕ) := Fin (r+D) × Fin n

def selected (n : ℕ) (p : Pattern r D u) : Finset (Slots r D n) :=
  p.val.2 ×ˢ univ

theorem selected_card (n : ℕ) (p : Pattern r D u) :
    (selected n p).card = (D + ∑ j, (p.val.1 j).card)*n := by
  rw [selected,card_product,card_univ,Fintype.card_fin,p.property.2]

def Realized (x : K) (r f D a z : ℕ) (u y : J → ℕ)
    (R : Slots r D (a-z) → Forms K D a u y) (H : Slots r D z → Forms K D a u y) :=
  block (payload x f D a u y) ≤ block (visible K D a u y) ⊔ rows K R univ ∧
    ∀ p : Pattern r D u, (block (survives K D a u y p.val.1) ⊔
      rows K R (selected (a-z) p) ⊔ rows K H (selected z p) :
        Submodule K (Forms K D a u y)) = ⊤

theorem realize {x : K} (hx : Good K f k x) (hu : ∀ j, u j ≤ k)
    (F : Integral r f D a z u y)
    (hq : Fintype.card (Pattern r D u) + 1 < Fintype.card K) :
    ∃ R H, Realized x r f D a z u y R H := by
  refine complete (block (visible K D a u y)) (block (payload x f D a u y))
    (fun p : Pattern r D u => block (survives K D a u y p.val.1))
    (selected (a-z)) (selected z) (Integral.pad r f D a z u y) hq ?_ ?_ ?_
  · have h := payload_dim x f D a u y
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← F.room]
    exact (Nat.add_le_add_right h _).trans_eq (Nat.add_assoc _ _ _)
  · intro p
    rw [selected_card,selected_card,add_assoc,← Nat.mul_add,Nat.sub_add_cancel F.residual]
    exact survives_dim K D F.hidden _
  · intro p
    have hb := F.rank_budget (fun j => (p.val.1 j).card)
      (fun j => by simpa using card_le_univ (p.val.1 j)) p.property.1
    rw [selected_card,add_assoc]
    exact (residual_dim hx hu D a y p.val.1).trans (Nat.add_le_add_left hb _)

def threshold (f k r D : ℕ) (u : J → ℕ) :=
  max (fieldBound f k) (Fintype.card (Pattern r D u) + 1)

/-- The initial and final codes coexist over every field above a bound
depending only on the profile, dimensions and matching. -/
theorem linear_row (K : Type) [Field K] [Fintype K] (hu : ∀ j, u j ≤ k)
    (F : Integral r f D a z u y) (hq : threshold f k r D u < Fintype.card K) :
    ∃ x : K, Good K f k x ∧ ∃ R H, Realized x r f D a z u y R H := by
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hq
  obtain ⟨x,hx⟩ := geometric K h₁
  exact ⟨x,hx,realize hx hu F h₂⟩

end InfoTheory.PaperProofs.MdsConvertibleCodes

/-! Allow arbitrary selection of residual-node read slots. -/
namespace InfoTheory.PaperProofs.MdsConvertibleCodes
open Finset Module

variable {K : Type} [Field K] [Fintype K] {J : Type} [Fintype J]
  {r a D f k pad : ℕ} {u y : J → ℕ} {x : K}

def live (T : Finset (Slots r D a)) (p : Pattern r D u) : Finset ↥T :=
  (selected a p).subtype (· ∈ T)

theorem live_card (T : Finset (Slots r D a)) (p : Pattern r D u) :
    (live T p).card = (selected a p ∩ T).card := by
  rw [live,card_subtype,filter_mem_eq_inter]

theorem live_sum (T : Finset (Slots r D a)) (p : Pattern r D u) :
    (live T p).card + (live Tᶜ p).card = (D+∑ j, (p.val.1 j).card)*a := by
  simp only [live,card_subtype,mem_compl,card_filter_add_card_filter_not,selected_card]

omit [Fintype K] in
def VariableRealized (x : K) (r f D a : ℕ) (u y : J → ℕ) (T : Finset (Slots r D a)) :=
  ∃ (R : ↥T → Forms K D a u y) (H : ↥(Tᶜ : Finset (Slots r D a)) → Forms K D a u y),
    block (payload x f D a u y) ≤ block (visible K D a u y) ⊔ rows K R univ ∧
    ∀ p : Pattern r D u, (block (survives K D a u y p.val.1) ⊔
      rows K R (live T p) ⊔ rows K H (live Tᶜ p) : Submodule K (Forms K D a u y)) = ⊤

theorem variable_realize (hx : Good K f k x) (hu : ∀ j, u j ≤ k) (hy : ∀ j, y j ≤ a)
    (hq : Fintype.card (Pattern r D u) + 1 < Fintype.card K)
    (T : Finset (Slots r D a)) (hroom : D*a + (∑ j, min (u j) f*y j) + pad ≤ T.card)
    (hcap : ∀ p : Pattern r D u,
      (live T p).card + (∑ j, ((p.val.1 j).card-min (p.val.1 j).card f)*y j) ≤
        (D+∑ j, (p.val.1 j).card)*a + pad) :
    VariableRealized x r f D a u y T := by
  refine complete (block (visible K D a u y)) (block (payload x f D a u y))
    (fun p : Pattern r D u => block (survives K D a u y p.val.1))
    (live T) (live Tᶜ) pad hq ?_ ?_ ?_
  · rw [Fintype.card_coe]
    have h := payload_dim x f D a u y
    apply (Nat.add_le_add_right h _).trans
    rw [add_assoc]
    exact Nat.add_le_add_left hroom _
  · intro p
    rw [add_assoc,live_sum]
    exact survives_dim K D hy _
  · intro p
    have h := residual_dim hx hu D a y p.val.1
    have hh := live_sum T p
    have ht := hcap p
    apply h.trans
    rw [add_assoc]
    exact Nat.add_le_add_left (by omega) _

end InfoTheory.PaperProofs.MdsConvertibleCodes
