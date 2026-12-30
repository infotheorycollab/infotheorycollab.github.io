module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Projective

/-! Nonwrapping burst cliques, systematic parity packing, and two strict-drop lower bounds. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Blocks

variable {k r t b m l : ℕ} {A Y : Type}

variable {g n a : ℕ}

def linearBurst (g : ℕ) (x y : Fin k → A) :=
  ∃ a : ℕ, ∀ i, x i ≠ y i → a ≤ i.val ∧ i.val ≤ a+g

theorem burst_cost {x y : Fin k → A} (h : linearBurst g x y) (b : ℕ) :
    dist b x y ≤ b+g := by
  by_cases hn : k ≤ b+g
  · exact (dist_le _ _ _).trans hn
  obtain ⟨a,h⟩ := h
  by_cases hk : k = 0
  · exact (dist_le _ _ _).trans (by omega)
  let z := min (k-1) (a+g)
  have hz : z < k := by unfold z;omega
  rw [← offset_card hz (by omega : b+g ≤ k)]
  apply card_le_card
  intro i hi
  obtain ⟨hi,j,hj,⟨hj',hxy⟩,hw⟩ := mem_starts.mp hi
  have hh := h ⟨j,hj'⟩ hxy
  dsimp only at hh
  exact mem_filter.mpr ⟨mem_range.mpr hi,by unfold offset z; split <;> omega⟩

theorem burst_head {x y : Fin k → A} (h : linearBurst g x y) (p : Fin r → A) :
    linearBurst g (cat x p) (cat y p) := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,fun i hi => ?_⟩
  unfold cat at hi
  split at hi
  · exact h _ hi
  exact (hi rfl).elim

theorem burst_tail {x y : Fin r → A} (h : linearBurst g x y) (u : Fin k → A) :
    linearBurst g (cat u x) (cat u y) := by
  obtain ⟨a,h⟩ := h
  refine ⟨k+a,fun i hi => ?_⟩
  unfold cat at hi
  split at hi
  · exact (hi rfl).elim
  have h1 := h _ hi
  dsimp only at h1;omega

def replaceRun (x : Fin k → A) (a : ℕ) (v : Fin g → A) (j : Fin k) : A :=
  if h : a ≤ j.val ∧ j.val < a+g then v ⟨j.val-a,by omega⟩ else x j

theorem run_reads (x : Fin k → A) (h : a+g ≤ k) (v : Fin g → A) (i : Fin g) :
    replaceRun x a v ⟨a+i.val,by omega⟩ = v i := by
  unfold replaceRun
  dsimp only
  split
  · apply congrArg v;apply Fin.ext;dsimp only;omega
  · omega

def burstWord (x : Fin k → A) (i : Fin (k-g)) (v : A × (Fin g → A)) (j : Fin k) :=
  if j.val = i.val then v.1 else replaceRun x (i.val+1) v.2 j

def origin (i : Fin (k-g)) : Fin k := ⟨i.val,by omega⟩

variable [Fintype A]

def layer (x : Fin k → A) (i : Fin (k-g)) :=
  (((univ.erase (x (origin i))) ×ˢ (univ : Finset (Fin g → A))).image (burstWord x i))

omit [Fintype A] in
theorem burstWord_inj (x : Fin k → A) (i : Fin (k-g)) : Function.Injective (burstWord x i) := by
  intro v w h
  apply Prod.ext
  · simpa [burstWord,origin] using congrFun h (origin i)
  funext j
  have e := congrFun h ⟨i.val+1+j.val,by omega⟩
  simp only [burstWord,ite_eq_right (by omega : i.val+1+j.val ≠ i.val),
    run_reads x (by omega : i.val+1+g ≤ k)] at e
  exact e

theorem layer_card (x : Fin k → A) (i : Fin (k-g)) :
    (layer x i).card = (Fintype.card A-1)*Fintype.card A^g := by
  rw [layer,card_image_of_injective _ (burstWord_inj x i),card_product,
    card_erase_of_mem (mem_univ _),card_univ,card_univ,Fintype.card_fun,Fintype.card_fin]

theorem layer_first {x y : Fin k → A} {i : Fin (k-g)} (hy : y ∈ layer x i) :
    x (origin i) ≠ y (origin i) ∧ ∀ j : Fin k, j.val < i.val → y j = x j := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨hne,_⟩ := mem_erase.mp (mem_product.mp hv).1
  refine ⟨by simpa [burstWord,origin] using hne.symm,fun j hj => ?_⟩
  unfold burstWord replaceRun
  split_ifs <;> first | rfl | omega

def block (g : ℕ) (x : Fin k → A) :=
  (univ.biUnion (layer (g := g) x)) ∪
    (univ.image (replaceRun (g := g) x (k-g)))

def blockSize (q g k : ℕ) := (k-g)*((q-1)*q^g) + q^g

theorem block_card (x : Fin k → A) (hg : g ≤ k) :
    (block g x).card = blockSize (Fintype.card A) g k := by
  have hd : (Set.univ : Set (Fin (k-g))).PairwiseDisjoint (layer (g := g) x) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro y hi hj
    rcases lt_or_gt_of_ne hij with h|h
    · exact (layer_first hi).1 ((layer_first hj).2 _ h).symm
    · exact (layer_first hj).1 ((layer_first hi).2 _ h).symm
  have hi : Function.Injective (replaceRun (g := g) x (k-g)) := by
    intro v w h
    funext i
    have he := congrFun h ⟨k-g+i.val,by omega⟩
    rwa [run_reads x (by omega : k-g+g ≤ k),run_reads x (by omega : k-g+g ≤ k)] at he
  unfold block
  rw [card_union_of_disjoint,card_biUnion (by simpa using hd),card_image_of_injective _ hi]
  · simp [layer_card,blockSize]
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hy
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy'
  apply (layer_first h).1
  unfold replaceRun origin
  dsimp only
  split <;> first | rfl | omega

theorem block_center (x : Fin k → A) (hg : g ≤ k) : x ∈ block g x := by
  · apply mem_union_right
    refine mem_image.mpr ⟨fun i => x ⟨k-g+i.val,by omega⟩,mem_univ _,?_⟩
    funext j
    unfold replaceRun
    split
    · apply congrArg x;apply Fin.ext;dsimp only;omega
    rfl
theorem block_burst {x y : Fin k → A} (h : y ∈ block g x) : linearBurst g x y := by
  rcases mem_union.mp h with h|h
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    refine ⟨i.val,fun j hj => ?_⟩
    unfold burstWord replaceRun at hj
    split_ifs at hj <;> first | omega | exact (hj rfl).elim
  obtain ⟨v,_,rfl⟩ := mem_image.mp h
  refine ⟨k-g,fun j hj => ?_⟩
  unfold replaceRun at hj
  split at hj <;> first | omega | exact (hj rfl).elim

end Blocks

section BlockCount

variable {k r t b m l : ℕ} {A Y : Type}

variable {g n q : ℕ}

theorem fill_parity [Nonempty A] {f : (Fin k → A) → Y} (hb : 1 ≤ b) (h : red f b t ≤ r) :
    ∃ p : (Fin k → A) → Fin r → A, Code f b t p := by
  induction r,h using Nat.le_induction with
  | base => exact red_attain hb f t
  | succ r _ ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    refine ⟨fun u => cat (p u) (fun _ : Fin 1 => a),?_⟩
    intro u v h
    apply (hp u v h).trans
    refine seam_lower (k := k+r) (r := 1) ?_
    intro j hj h'
    obtain ⟨hj',hne⟩ := h'
    refine ⟨by omega,?_⟩
    unfold cat at *
    dsimp only at *
    split_ifs at * <;> first | exact hne | omega

variable [Fintype A]

theorem block_count {x : Fin k → A} {f : (Fin k → A) → Y}
    {p : (Fin k → A) → Fin r → A} (hp : Code f b t p)
    (h : b+g ≤ t) (hk : g ≤ k) (hr : g ≤ r) (hi : Set.InjOn f ↑(block g x)) :
    blockSize (Fintype.card A) g k + blockSize (Fintype.card A) g r ≤ Fintype.card A^r+1 := by
  let S := (block g x).erase x
  have hx := block_center x hk
  have near (u : Fin k → A) (hu : u ∈ block g x) (w : Fin r → A) :
      dist b (cat x w) (cat u w) ≤ t :=
    (burst_cost (burst_head (block_burst hu) w) b).trans h
  have hinj : Set.InjOn p ↑S := by
    intro u hu v hv e
    by_contra hne
    have h1 := (mem_erase.mp hu).2
    have h2 := (mem_erase.mp hv).2
    have hd := hp u v (mt (hi h1 h2) hne)
    rw [e] at hd
    have h3 := hd.trans (dist_triangle b _ (cat x (p v)) _)
    rw [dist_symm b (cat u _)] at h3
    have := near u h1 (p v); have := near v h2 (p v);omega
  have hd : Disjoint (S.image p) (block g (p x)) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    have h1 := (hp x u (mt (hi hx hu) hne.symm)).trans (dist_triangle b _ (cat x (p u)) _)
    have h2 := (burst_cost (burst_tail (block_burst hz') x) b).trans h
    have h3 := near u hu (p u)
    omega
  have h1 := card_le_univ (S.image p ∪ block g (p x))
  rw [card_union_of_disjoint hd,card_image_of_injOn hinj,block_card _ hr,
    Fintype.card_fun,Fintype.card_fin] at h1
  unfold S at h1
  rw [card_erase_of_mem hx,block_card _ hk] at h1
  omega

variable [Nontrivial A]

theorem block_lower (hb : 1 ≤ b) (h : b+g ≤ t) (hk : g ≤ k) (l : ℕ) :
    min l (blockSize (Fintype.card A) g k) ≤ Fintype.card A^R A k b t l := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  let x (_ : Fin k) := a
  rw [← block_card x hk]
  refine (clique_lower hb ?_ ?_ l (t := t)).2
  · intro u hu v hv
    apply (dist_triangle b _ x _).trans
    rw [dist_symm b u x]
    have := (burst_cost (block_burst hu) b).trans h
    have := (burst_cost (block_burst hv) b).trans h
    omega
  intro r z u hu v hv
  apply (dist_triangle b _ (cat x z) _).trans
  rw [dist_symm b (cat u z)]
  have := (burst_cost (burst_head (block_burst hu) z) b).trans h
  have := (burst_cost (burst_head (block_burst hv) z) b).trans h
  omega

theorem block_packing (hb : 1 ≤ b) (h : b+g ≤ t) (hk : g ≤ k) (hr : g ≤ r)
    (hl : blockSize (Fintype.card A) g k ≤ l) (hu : R A k b t l ≤ r) :
    blockSize (Fintype.card A) g k + blockSize (Fintype.card A) g r ≤ Fintype.card A^r+1 := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  let x (_ : Fin k) := a
  obtain ⟨Y,f,hf,hi⟩ := label_set ⟨x,block_center x hk⟩ ((block_card x hk).le.trans hl) b t
  obtain ⟨p,hp⟩ := fill_parity hb ((red_le_R hb hf).trans hu)
  exact block_count hp h hk hr hi

end BlockCount

section Strict

variable {k r t b m l : ℕ} {A Y : Type}

variable {q n : ℕ}

theorem geometric_points (hq : 2 ≤ q) (r : ℕ) :
    1 + (q-1)*projectivePoints q r = q^r := by
  have h : ∃ D : ℕ, q^r = 1+(q-1)*D := by
    induction r with
    | zero => exact ⟨0,by simp⟩
    | succ r ih =>
      obtain ⟨D,hD⟩ := ih
      refine ⟨1+D*q,?_⟩
      rw [pow_succ,hD]
      nlinarith [show q-1+1=q by omega]
  obtain ⟨D,hD⟩ := h
  rw [projectivePoints,hD,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by omega)]

theorem point_limit (hq : 2 ≤ q) (hk : 1 ≤ k) (h : t+1 ≤ r)
    (hr : r+1 = threshold q t k) :
    q^(r+1)+1 < blockSize q 1 k + blockSize q 1 (r+1) := by
  have h1 : projectivePoints q r < k+r := by
    by_contra! he
    have h2 : threshold q t k ≤ r := Nat.sInf_le ⟨h,he⟩
    omega
  have h2 : projectivePoints q r ≤ k-1+r := by omega
  have h3 := Nat.mul_le_mul_right ((q-1)*q) h2
  rw [Nat.add_mul] at h3
  rw [pow_succ,← geometric_points hq r]
  unfold blockSize
  rw [pow_one,Nat.add_sub_cancel]
  nlinarith

variable [Fintype A] [Nontrivial A]

theorem point_drop_lower (ht : 3 ≤ t) (hk : 2*t+1 ≤ k)
    (h : t+2 ≤ threshold (Fintype.card A) t k)
    (hl : 1+Fintype.card A*(Fintype.card A-1)*k-(Fintype.card A-1)^2 ≤ l) :
    threshold (Fintype.card A) t k < R A k (t-1) t l := by
  let q := Fintype.card A
  have hq : 2 ≤ q := Fintype.one_lt_card
  have h1 : blockSize q 1 k ≤ l := by
    apply le_trans _ hl
    apply Nat.le_sub_of_add_le
    unfold blockSize
    rw [pow_one]
    change _ + (q-1)^2 ≤ 1+q*(q-1)*k
    have e : (k-1)*((q-1)*q)+(q-1)*q = k*((q-1)*q) := by
      rw [← Nat.succ_mul,show (k-1).succ = k by omega]
    have e' : q+(q-1)^2 = 1+(q-1)*q := by nlinarith [show q-1+1=q by omega]
    nlinarith only [e,e']
  change t+2 ≤ threshold q t k at h
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show threshold q t k ≠ 0 by exact ne_of_gt (lt_of_lt_of_le (by omega : 0 < t+2) h))
  by_contra! hu
  rw [hr] at h
  rw [hr] at hu
  exact (point_limit hq (by omega) (by omega) hr.symm).not_ge
    (block_packing (by omega : 1 ≤ t-1) (by omega) (by omega) (by omega) h1 hu)

def fireLength (q m : ℕ) := 3*(q^m-1)-(m+3)

theorem fire_size (hq : 2 ≤ q) (hm : 6 ≤ m) :
    2 ≤ fireLength q m ∧ q^(m+3) < 1+(q-1)*q^2*(fireLength q m-2) := by
  have h : m+8 < q^m := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hq m)
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ m _ ih => rw [pow_succ];omega
  have h1 : 2*q^m < fireLength q m-2 := by unfold fireLength;omega
  refine ⟨by omega,?_⟩
  have h2 := Nat.mul_le_mul_right (q^2*q^m) (show q ≤ (q-1)*2 by omega)
  have h3 := Nat.mul_le_mul_left ((q-1)*q^2) h1.le
  rw [pow_add]
  nlinarith only [h2,h3]

theorem fire_drop_lower (ht : 4 ≤ t) (hm : t+2 ≤ m)
    (hl : 1+(Fintype.card A-1)*Fintype.card A^2*(fireLength (Fintype.card A) m-2) ≤ l) :
    m+3 < R A (fireLength (Fintype.card A) m) (t-2) t l := by
  let q := Fintype.card A
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨hk,h⟩ := fire_size hq (show 6 ≤ m by omega)
  have hb : 1+(q-1)*q^2*(fireLength q m-2) ≤ blockSize q 2 (fireLength q m) := by
    unfold blockSize
    rw [mul_comm (fireLength q m-2)]
    have : 0 < q^2 := by positivity
    omega
  have h1 := (h.trans_le (le_min hl hb)).trans_le
    (block_lower (A := A) (by omega : 1 ≤ t-2) (by omega : t-2+2 ≤ t) hk l)
  exact lt_of_not_ge (fun he => h1.not_ge (Nat.pow_le_pow_right (by omega) he))

end Strict

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
