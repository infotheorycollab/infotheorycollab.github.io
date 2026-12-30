module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Growth
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Biclique

/-! Pattern barriers and a weight argument for arbitrary cyclic widths. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Barrier

variable {k r t b m l : ℕ} {A Y : Type}

variable {M : ℕ} {j : Fin r}

abbrev Pattern (r : ℕ) := Finset (Fin r)
def signature (I : Finset (Pattern r)) (x : Tup r M) := I.image (fun p => p.image x.val)

theorem signature_card (I : Finset (Pattern r)) (x : Tup r M) :
    (signature I x).card = I.card := by
  exact card_image_of_injective _ (image_injective x.property.injective)

theorem signature_edge {I : Finset (Pattern r)} (x y : Tup r M)
    (he : (diffSet (signature I x) (signature I y)).card ≤ 2*t) :
    (signature I x \ signature I y).card ≤ t ∧
    (signature I y \ signature I x).card ≤ t := by
  have h1 := card_sdiff_add_card_inter (signature I x) (signature I y)
  have h2 := card_sdiff_add_card_inter (signature I y) (signature I x)
  rw [signature_card] at h1 h2
  rw [inter_comm] at h2
  have hd : Disjoint (signature I x \ signature I y) (signature I y \ signature I x) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have h3 : diffSet (signature I x) (signature I y) =
      (signature I x \ signature I y) ∪ (signature I y \ signature I x) := by
    ext; simp [mem_diffSet]
  rw [h3,card_union_of_disjoint hd] at he
  omega

def consecutive (s : ℕ) (hs : r+s ≤ M) : Tup r M :=
  ⟨fun i => ⟨i.val+s,by omega⟩,fun i j h => Nat.add_lt_add_right h s⟩

theorem consecutive_edge (s : ℕ) (hs : r+(s+1) ≤ M) :
    Shift (consecutive s (by omega : r+s ≤ M)) (consecutive (s+1) hs) := by
  constructor
  · intro i; simp [consecutive]
  · intro i j h; ext; simp [consecutive]; omega

theorem signature_lost (I : Finset (Pattern r)) (j : Fin r) (x y : Tup r M)
    (h : ∀ i, x.val j ≠ y.val i) :
    (I.filter fun p => j ∈ p).card ≤ (signature I x \ signature I y).card := by
  refine card_le_card_of_injOn (fun p => p.image x.val) ?_ (image_injective x.property.injective).injOn
  intro p hp
  obtain ⟨hp,hj⟩ := mem_filter.mp hp
  refine mem_sdiff.mpr ⟨mem_image_of_mem _ hp,?_⟩
  intro hn
  obtain ⟨q,_,he⟩ := mem_image.mp hn
  have hm := mem_image_of_mem x.val hj
  dsimp only at he
  rw [← he] at hm
  obtain ⟨a,_,ea⟩ := mem_image.mp hm
  exact h a ea.symm

theorem two_losses {X : Type} [DecidableEq X] (S T U : Finset X)
    (h1 : (S \ T).card ≤ t) (h2 : (T \ U).card ≤ t) : (S \ U).card ≤ 2*t := by
  have h : S \ U ⊆ (S \ T) ∪ (T \ U) := by intro x; simp; tauto
  have := (card_le_card h).trans (card_union_le _ _)
  omega

theorem slot_count (I : Finset (Pattern r)) (hM : r+2 ≤ M)
    (hj : j.val < 2 ∨ r ≤ j.val+2)
    (h : ∀ x y : Tup r M, Shift x y → (diffSet (signature I x) (signature I y)).card ≤ 2*t) :
    (I.filter fun p => j ∈ p).card ≤ 2*t := by
  let x := consecutive 0 (by omega : r+0 ≤ M)
  let y := consecutive 1 (by omega : r+1 ≤ M)
  let z := consecutive 2 hM
  have h1 := signature_edge x y (h _ _ (consecutive_edge 0 (by omega)))
  have h2 := signature_edge y z (h _ _ (consecutive_edge 1 hM))
  rcases hj with hj|hj
  · have he (i) : x.val j ≠ z.val i := by simp [x,z,consecutive]; omega
    exact (signature_lost I j x z he).trans (two_losses _ _ _ h1.1 h2.1)
  have he (i) : z.val j ≠ x.val i := by simp [x,z,consecutive]; omega
  exact (signature_lost I j z x he).trans (two_losses _ _ _ h2.2 h1.2)

def variableTuple (hM : r+2 ≤ M) (j : Fin r) (a : Fin (M-r+1)) : Tup r M :=
  ⟨fun i => ⟨if i.val < j.val then i.val else if i.val = j.val then i.val+a.val else i.val+(M-r),
    by split_ifs <;> omega⟩,by
    intro u v h
    simp only [Fin.mk_lt_mk]
    split_ifs <;> omega⟩

theorem stable_coordinates (hM : r+2 ≤ M) (j : Fin r) (a c : Fin (M-r+1))
    (I : Finset (Pattern r)) :
    signature (I.filter fun p => j ∉ p) (variableTuple hM j a) =
    signature (I.filter fun p => j ∉ p) (variableTuple hM j c) := by
  refine image_congr fun p hp => image_congr fun i hi => ?_
  have h : i.val ≠ j.val := by intro he; exact (mem_filter.mp hp).2 (Fin.ext he ▸ hi)
  simp [variableTuple,h]

theorem center_distance (I : Finset (Pattern r)) (j : Fin r) (x : Tup r M) :
    (diffSet (signature (I.filter fun p => j ∉ p) x) (signature I x)).card =
      (I.filter fun p => j ∈ p).card := by
  have hs : signature (I.filter fun p => j ∉ p) x ⊆ signature I x :=
    image_mono _ (filter_subset _ _)
  have he : diffSet (signature (I.filter fun p => j ∉ p) x) (signature I x) =
      signature I x \ signature (I.filter fun p => j ∉ p) x := by
    ext y
    rw [mem_diffSet,mem_sdiff]
    exact ⟨fun h => h.elim (fun h => (h.2 (hs h.1)).elim) id,Or.inr⟩
  rw [he,card_sdiff_of_subset hs,signature_card,signature_card]
  have := card_filter_add_card_filter_not (s := I) (fun p => j ∈ p)
  omega

/-- Binary words are represented by their supports. The center is itself
supported only on coordinates used by actual tuples, also for mixed arities. -/
theorem block_barrier (I : Finset (Pattern r)) (hM : r+2 ≤ M)
    (hj : j.val < 2 ∨ r ≤ j.val+2)
    (h : ∀ x y : Tup r M, Shift x y → (diffSet (signature I x) (signature I y)).card ≤ 2*t)
    (f : Finset (Pattern M) → Y) (g : Fin M ↪ Y)
    (hf : ∀ x : Tup r M, f (signature I x) = g (x.val j)) :
    ∃ S : Finset (Pattern M), (∀ x : Fin (M-r+1), S ⊆ signature I (variableTuple hM j x)) ∧
      M-r+1 ≤ ((univ.filter fun U => (diffSet S U).card ≤ 2*t).image f).card := by
  let z : Fin (M-r+1) := ⟨0,by omega⟩
  let S := signature (I.filter fun p => j ∉ p) (variableTuple hM j z)
  refine ⟨S,?_,?_⟩
  · intro a
    unfold S
    rw [stable_coordinates hM j z a]
    exact image_mono _ (filter_subset _ _)
  let F (a : Fin (M-r+1)) := f (signature I (variableTuple hM j a))
  have he (a : Fin (M-r+1)) : F a = g ((variableTuple hM j a).val j) := hf _
  have hi : Function.Injective F := by
    intro a c h
    rw [he,he] at h
    have hh := congrArg Fin.val (g.injective h)
    simp [variableTuple] at hh
    exact Fin.ext hh
  refine le_trans (show M-r+1 ≤ (univ.image F).card by rw [card_image_of_injective _ hi];simp)
    (card_le_card ?_)
  intro y hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨signature I (variableTuple hM j a),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  unfold S
  rw [stable_coordinates hM j z a,center_distance]
  exact slot_count I hM hj h

end Barrier

section Chain

variable {k r t b m l : ℕ} {A Y : Type}

variable {M : ℕ}

/-- A run of r shifts connects any two separated r-tuples. -/
def run (x y : Tup r M) (h : ∀ i j, x.val i < y.val j) (n : ℕ) (hn : n ≤ r) : Tup r M :=
  ⟨fun i => if hi : i.val+n < r then x.val ⟨i.val+n,hi⟩ else y.val ⟨i.val+n-r,by omega⟩,by
    intro i j hij
    dsimp only
    split_ifs
    · exact x.property (by simp;omega)
    · exact h _ _
    · omega
    · exact y.property (by simp;omega)⟩

theorem run_edge (x y : Tup r M) (h : ∀ i j, x.val i < y.val j) (n : ℕ) (hn : n < r) :
    Shift (run x y h n hn.le) (run x y h (n+1) hn) := by
  constructor
  · intro i
    unfold run
    dsimp only
    split_ifs
    · exact x.property (by simp)
    · exact h _ _
    · omega
    · exact y.property (by simp;omega)
  · intro i j hij
    unfold run
    dsimp only
    split_ifs
    · apply congrArg x.val; apply Fin.ext; dsimp only; omega
    · omega
    · omega
    · apply congrArg y.val; apply Fin.ext; dsimp only; omega

theorem anchor_bound (w : Tup r M → Fin k → A)
    (he : ∀ x y, Shift x y → dist b (w x) (w y) ≤ 2*t)
    (x y : Tup r M) (h : ∀ i j, x.val i < y.val j) :
    dist b (w x) (w y) ≤ r*(2*t) := by
  have h1 (n) (hn : n ≤ r) : dist b (w x) (w (run x y h n hn)) ≤ n*(2*t) := by
    induction n with
    | zero =>
      have e : run x y h 0 hn = x := by
        apply Subtype.ext; funext i; simp [run]
      rw [e,refl_dist]; omega
    | succ n ih =>
      rw [Nat.succ_mul]
      exact (dist_triangle b _ (w (run x y h n (by omega))) _).trans
        (Nat.add_le_add (ih (by omega)) (he _ _ (run_edge x y h n hn)))
  have e : run x y h r le_rfl = y := by
    apply Subtype.ext; funext i; simp [run]
  simpa [e] using h1 r le_rfl

def prepend (x : Tup r M) (a : ℕ) (ha : ∀ i, a < (x.val i).val) : Tup r M :=
  ⟨fun i => if hi : i.val = 0 then ⟨a,lt_trans (ha i) (x.val i).isLt⟩
    else x.val ⟨i.val-1,by omega⟩,by
    intro i j hij
    dsimp only
    split_ifs
    · omega
    · exact ha _
    · omega
    · exact x.property (by simp;omega)⟩

theorem prepend_edge (x : Tup r M) (a : ℕ) (ha : ∀ i, a < (x.val i).val) :
    Shift (prepend x a ha) x := by
  constructor
  · intro i
    unfold prepend
    dsimp only
    split
    · exact ha _
    · exact x.property (by rw [Fin.lt_def]; dsimp only; omega)
  · intro i j hij
    unfold prepend
    dsimp only
    split
    · omega
    · apply congrArg x.val; apply Fin.ext; dsimp only; omega

theorem prepend_mono (x : Tup r M) (a : ℕ) (ha : ∀ i, a < (x.val i).val) (i) :
    a ≤ ((prepend x a ha).val i).val ∧ (prepend x a ha).val i < x.val i := by
  refine ⟨?_,(prepend_edge x a ha).1 _⟩
  unfold prepend
  dsimp only
  split
  · exact le_rfl
  · exact (ha _).le

def backTwo (x : Tup r M) (a : ℕ) (ha : ∀ i, a+1 < (x.val i).val) : Tup r M :=
  prepend (prepend x (a+1) ha) a (fun i => (prepend_mono x _ ha i).1)

theorem backTwo_entry (x : Tup r M) (a : ℕ) (ha : ∀ i, a+1 < (x.val i).val)
    (j : Fin r) (hj : j.val < 2) : ((backTwo x a ha).val j).val = a+j.val := by
  unfold backTwo prepend
  dsimp only
  split_ifs <;> simp_all; omega

theorem backTwo_range (x : Tup r M) (a : ℕ) (ha : ∀ i, a+1 < (x.val i).val) (i) :
    a ≤ ((backTwo x a ha).val i).val ∧ (backTwo x a ha).val i < x.val i := by
  have h := prepend_mono (prepend x (a+1) ha) a (fun i => (prepend_mono x _ ha i).1) i
  exact ⟨h.1,h.2.trans (prepend_mono x _ ha i).2⟩

theorem backTwo_distance (x : Tup r M) (a : ℕ) (ha : ∀ i, a+1 < (x.val i).val)
    (w : Tup r M → Fin k → A) (he : ∀ x y, Shift x y → dist b (w x) (w y) ≤ 2*t) :
    dist b (w (backTwo x a ha)) (w x) ≤ 4*t := by
  have h := (dist_triangle b (w (backTwo x a ha)) (w (prepend x (a+1) ha)) (w x)).trans
    (Nat.add_le_add (he _ _ (prepend_edge _ _ _)) (he _ _ (prepend_edge _ _ _)))
  omega

def reverseTuple (x : Tup r M) : Tup r M :=
  ⟨fun i => Fin.rev (x.val (Fin.rev i)),fun _ _ h =>
    Fin.rev_lt_rev.mpr (x.property (Fin.rev_lt_rev.mpr h))⟩

theorem reverse_edge {x y : Tup r M} (h : Shift x y) :
    Shift (reverseTuple y) (reverseTuple x) := by
  refine ⟨fun i => Fin.rev_lt_rev.mpr (h.1 _),?_⟩
  intro i j hij
  exact congrArg Fin.rev (h.2 j.rev i.rev (by simp [Fin.val_rev];omega)).symm

end Chain

section BarrierProof

variable {k r t b m l : ℕ} {A Y : Type}

variable {M : ℕ} {x y z : Fin k → A}

/-- In two shifts the distance can grow by 4t. If weight relative to z does
not increase, at most 2t discrepancies lie outside the old support. -/
theorem outside_support (h : dist b x y ≤ 4*t) (he : dist b z x ≤ dist b z y) :
    (starts k b (neqAt z x) \ starts k b (neqAt z y)).card ≤ 2*t := by
  let S := starts k b (neqAt z x)
  let T := starts k b (neqAt z y)
  have h1 := card_sdiff_add_card_inter S T
  have h2 := card_sdiff_add_card_inter T S
  rw [inter_comm] at h2
  have hd : Disjoint (S \ T) (T \ S) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have hs : (S \ T) ∪ (T \ S) ⊆ starts k b (neqAt x y) := by
    intro i hi
    apply mem_starts.mpr
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      obtain ⟨hi,j,hj,⟨hj',hd⟩,hw⟩ := mem_starts.mp hi
      refine ⟨hi,j,hj,⟨hj',fun e => hn (mem_starts.mpr ⟨hi,j,hj,⟨hj',?_⟩,hw⟩)⟩,hw⟩
      exact e ▸ hd
    · obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      obtain ⟨hi,j,hj,⟨hj',hd⟩,hw⟩ := mem_starts.mp hi
      refine ⟨hi,j,hj,⟨hj',fun e => hn (mem_starts.mpr ⟨hi,j,hj,⟨hj',?_⟩,hw⟩)⟩,hw⟩
      exact e.symm ▸ hd
  have h3 := card_le_card hs
  rw [card_union_of_disjoint hd] at h3
  change (S \ T).card + (T \ S).card ≤ dist b x y at h3
  change S.card ≤ T.card at he
  change (S \ T).card ≤ _
  omega

def patch (z : Fin k → A) (T : Finset (Fin k)) (a : ↥T → A) (i : Fin k) :=
  if hi : i ∈ T then a ⟨i,hi⟩ else z i

def region (b : ℕ) (T : Finset ℕ) (hk : 0 < k) :=
  T.biUnion fun i => (univ : Finset (Fin b)).image (fun a => (⟨(i+a.val)%k, Nat.mod_lt _ hk⟩ : Fin k))

theorem card_region (T : Finset ℕ) (hk : 0 < k) : (region b T hk).card ≤ T.card*b := by
  unfold region
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun i _ => card_image_le)).trans (by simp)

theorem patch_near (hk : 0 < k) (hb : b ≤ k) (h : dist b x y ≤ 4*t)
    (he : dist b z x ≤ dist b z y) :
    dist b (patch z (region b (starts k b (neqAt z y)) hk) (fun i => x i.val)) x ≤ 2*t := by
  refine le_trans (card_le_card ?_) (outside_support h he)
  intro i hi
  have hi' := (mem_starts.mp hi).1
  obtain ⟨a,hd⟩ := (read_iff _ _ ⟨i,hi'⟩ hb).mp hi
  unfold patch at hd
  split at hd
  · exact (hd rfl).elim
  rename_i hn
  exact mem_sdiff.mpr ⟨(read_iff _ _ ⟨i,hi'⟩ hb).mpr ⟨a,hd⟩,fun h1 => hn
    (mem_biUnion.mpr ⟨i,h1,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩)⟩

variable [Fintype A] [Nontrivial A] {f : (Fin k → A) → Y}

/-- All lower-weight alternatives can be covered by q^(Rb) cyclic balls. -/
theorem grow_weight {R n : ℕ} (hk : 0 < k) (hb : b ≤ k) (hf : Local f b t l)
    (hx : Fin n → Fin k → A) (hs : ∀ i, dist b (hx i) y ≤ 4*t)
    (hR : dist b z y ≤ R) (hi : Function.Injective (f ∘ hx))
    (hn : Fintype.card A^(R*b) * l < n) : ∃ i, dist b z y < dist b z (hx i) := by
  by_contra! h
  let T := region b (starts k b (neqAt z y)) hk
  let C (a : ↥T → A) := (ball (patch z T a) b (2*t)).image f
  have h1 : univ.image (f ∘ hx) ⊆ univ.biUnion C := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨fun j => hx i j.val,mem_univ _,
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,patch_near hk hb (hs i) (h i)⟩)⟩
  have h2 := (card_le_card h1).trans (card_biUnion_le.trans
    (sum_le_sum (fun a _ => hf (patch z T a))))
  rw [card_image_of_injOn hi.injOn,card_univ,Fintype.card_fin,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fun,Fintype.card_coe] at h2
  have h3 : T.card ≤ R*b := (card_region _ hk).trans (Nat.mul_le_mul_right b hR)
  exact hn.not_ge (h2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos h3)))

def shiftBudget (q b r t l : ℕ) := (r*(2*t)+1)*(q^(r*(2*t)*b)*l+2) + 2*r

theorem left_obstruction (j : Fin r) (hj : j.val < 2)
    (w : Tup r M → Fin k → A) (he : ∀ x y, Shift x y → dist b (w x) (w y) ≤ 2*t)
    (hk : 0 < k) (hb : b ≤ k) (hf : Local f b t l) (g : Fin M ↪ Y) (hg : ∀ x, f (w x) = g (x.val j)) :
    M < shiftBudget (Fintype.card A) b r t l := by
  by_contra! h
  let R := r*(2*t)
  let n := Fintype.card A^(R*b)*l+1
  let D := n+1
  let P := (R+1)*D
  change P+2*r ≤ M at h
  let y : Tup r M := ⟨fun i => ⟨P+r+i.val,by omega⟩,fun _ _ he => Nat.add_lt_add_left he _⟩
  let z := w y
  have hbound (x : Tup r M) (hx : ∀ i, (x.val i).val < P+r) : dist b z (w x) ≤ R := by
    rw [dist_symm]
    exact anchor_bound w he x y (fun i j => by rw [Fin.lt_def]; exact lt_of_lt_of_le (hx i) (Nat.le_add_right (P+r) j.val))
  have H (s : ℕ) (hs : s ≤ R+1) : ∃ x : Tup r M,
      (∀ i, (R+1-s)*D ≤ (x.val i).val ∧ (x.val i).val < P+r) ∧ s ≤ dist b z (w x) := by
    induction s with
    | zero =>
      exact ⟨⟨fun i => ⟨P+i.val,by omega⟩,fun _ _ he => Nat.add_lt_add_left he _⟩,
        fun i => ⟨Nat.le_add_right _ _,Nat.add_lt_add_left i.isLt _⟩,Nat.zero_le _⟩
    | succ s ih =>
      obtain ⟨x,hx,h1⟩ := ih (by omega)
      let a := (R+1-(s+1))*D
      have hs' : (R+1-s)*D = a+D := by
        rw [show R+1-s = (R+1-(s+1))+1 by omega,Nat.succ_mul]
      have h2 (b : Fin n) (i) : a+b.val+1 < (x.val i).val := by
        have hh := (hx i).1
        rw [hs'] at hh
        unfold D at hh
        omega
      let W (b : Fin n) := backTwo x (a+b.val) (h2 b)
      have h3 : Function.Injective (f ∘ (w ∘ W)) := by
        intro b c e
        simp only [Function.comp_apply,hg] at e
        have h4 := congrArg Fin.val (g.injective e)
        unfold W at h4
        rw [backTwo_entry _ _ _ _ hj,backTwo_entry _ _ _ _ hj] at h4
        omega
      obtain ⟨b,hb⟩ := grow_weight hk hb hf (w ∘ W)
        (fun b => backTwo_distance x _ (h2 b) w he) (hbound x (fun i => (hx i).2)) h3
        (Nat.lt_succ_self _)
      refine ⟨W b,?_,lt_of_le_of_lt h1 hb⟩
      intro i
      have h4 := backTwo_range x _ (h2 b) i
      exact ⟨(Nat.le_add_right _ _).trans h4.1,lt_trans h4.2 (hx i).2⟩
  obtain ⟨x,hx,h1⟩ := H (R+1) le_rfl
  exact (Nat.not_succ_le_self R) (h1.trans (hbound x (fun i => (hx i).2)))

theorem unrestricted_barrier (j : Fin r) (hj : j.val < 2 ∨ r ≤ j.val+2)
    (w : Tup r M → Fin k → A) (he : ∀ x y, Shift x y → dist b (w x) (w y) ≤ 2*t)
    (hk : 0 < k) (hb : b ≤ k) (hf : Local f b t l) (g : Fin M ↪ Y) (hg : ∀ x, f (w x) = g (x.val j)) :
    M < shiftBudget (Fintype.card A) b r t l := by
  rcases hj with hj|hj
  · exact left_obstruction j hj w he hk hb hf g hg
  let g' : Fin M ↪ Y := ⟨g ∘ Fin.rev,g.injective.comp Fin.rev_injective⟩
  refine left_obstruction j.rev (by simp [Fin.val_rev];omega) (w ∘ reverseTuple) ?_ hk hb hf g' ?_
  · intro x y h
    rw [dist_symm]; exact he _ _ (reverse_edge h)
  · intro x; simp [reverseTuple,hg,g']

theorem shift_barrier (hr : r = 3 ∨ r = 4) (j : Fin r)
    (w : Tup r M → Fin k → A) (he : ∀ x y, Shift x y → dist 1 (w x) (w y) ≤ 2)
    (hk : 0 < k) (hf : Local f 1 1 l) (g : Fin M ↪ Y) (hg : ∀ x, f (w x) = g (x.val j)) :
    M < shiftBudget (Fintype.card A) 1 r 1 l :=
  unrestricted_barrier j (by omega) w he hk hk hf g hg

end BarrierProof

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
