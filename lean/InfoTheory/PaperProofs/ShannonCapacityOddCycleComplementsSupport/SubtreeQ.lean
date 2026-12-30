import InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.SubtreeD

/-!
# Invariants (I1)–(I3) of the subtree-freeing families `Q(m, x, i, cov)` (Theorem 2)

For extremal `x ∈ {1, 2m}` (and `m ≥ 2` when `cov`), `QGood` collects:
lengths and letters, the star bound `stars ≤ d_k(4)`, internal separation (I1), neighbour
separation from ordinary lists (I2, for `m ≥ 2`), the hit guarantee (I3, when `cov = false`)
and the binary weight identity `∑ 2^{stars} = 2^{d(m) - 1}`.
-/

namespace InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree

variable {k : ℕ} {R : ℕ → Bool}

/-- Letters are stars or lie in `[1, 2k]`. -/
def Letters (k : ℕ) (p : List (Option ℕ)) : Prop :=
  ∀ c ∈ p, c = none ∨ ∃ a, c = some a ∧ 1 ≤ a ∧ a ≤ 2 * k

theorem Fixed.letters {p : List (Option ℕ)} (h : Fixed k p) : Letters k p :=
  fun c hc => Or.inr (h c hc)

theorem Letters.append {u v : List (Option ℕ)} (hu : Letters k u) (hv : Letters k v) :
    Letters k (u ++ v) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  exacts [hu c h, hv c h]

theorem QF_of_le {f m x i : ℕ} {c : Bool} (h : k ≤ m) :
    QF k R f m x i c = [[some (leafVal k R m x i)]] := by
  cases f <;> simp [QF, h]

theorem QF_succ_true {f m x i : ℕ} (h : ¬ k ≤ m) :
    QF k R (f + 1) m x i true = (LF k R f (m + 1) (if x = 1 then 3 else 2 * m) i).map
      fun w => w ++ List.replicate (dF k f (2 * m)) none := by
  simp [QF, h]

theorem QF_succ_false {f m x i : ℕ} (h : ¬ k ≤ m) :
    QF k R (f + 1) m x i false =
      branch k R f m x (2 * x) i (QF k R f) ++ branch k R f m (x + 2) (2 * x - 1) i (QF k R f) := by
  simp [QF, h]

theorem ext_eq_true {m x : ℕ} : ext m x = true ↔ x = 1 ∨ x = 2 * m := by simp [ext]

theorem mem_branch_ext {f m a b i : ℕ} {Qr : ℕ → ℕ → ℕ → Bool → List (List (Option ℕ))}
    {p : List (Option ℕ)} (h : ext (m + 1) a = true) :
    p ∈ branch k R f m a b i Qr ↔ ∃ w ∈ LF k R f (2 * m) b (i + dF k f (m + 1)),
      ∃ v ∈ Qr (m + 1) a i (hit k w), p = v ++ w := by
  simp only [branch, h, if_true, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨w, hw, v, hv, rfl⟩; exact ⟨w, hw, v, hv, rfl⟩
  · rintro ⟨w, hw, v, hv, rfl⟩; exact ⟨w, hw, v, hv, rfl⟩

theorem mem_branch_int {f m a b i : ℕ} {Qr : ℕ → ℕ → ℕ → Bool → List (List (Option ℕ))}
    {p : List (Option ℕ)} (h : ext (m + 1) a = false) :
    p ∈ branch k R f m a b i Qr ↔ ∃ w ∈ LF k R f (m + 1) a i,
      ∃ v ∈ Qr (2 * m) b (i + dF k f (m + 1)) (hit k w), p = w ++ v := by
  simp only [branch, h, Bool.false_eq_true, if_false, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨w, hw, v, hv, rfl⟩; exact ⟨w, hw, v, hv, rfl⟩
  · rintro ⟨w, hw, v, hv, rfl⟩; exact ⟨w, hw, v, hv, rfl⟩

theorem hit_single {a : ℕ} : hit k [some a] = true ↔ a = 1 ∨ a = 2 * k := by
  simp [hit]

theorem stars_replicate_none (n : ℕ) : stars (List.replicate n (none : Option ℕ)) = n := by
  simp [stars, List.count_replicate]

/-- The invariant package for `Q(m, x, i, cov)` at fuel `f`. -/
def QGood (k : ℕ) (R : ℕ → Bool) (f m x i : ℕ) (cov : Bool) : Prop :=
  (∀ p ∈ QF k R f m x i cov, p.length = dF k f m ∧ Letters k p ∧ stars p ≤ d k 4) ∧
  (QF k R f m x i cov).Pairwise (lsep k) ∧
  (2 ≤ m → ∀ x', 1 ≤ x' → x' ≤ 2 * m → (x + 1 = x' ∨ x' + 1 = x) →
    Cross k (QF k R f m x i cov) (LF k R f m x' i)) ∧
  (cov = false → ∀ p ∈ QF k R f m x i cov, hit k p = true) ∧
  ((QF k R f m x i cov).map fun p => 2 ^ stars p).sum = 2 ^ (dF k f m - 1)

/-- Sum of a function that is constant on the members of a list. -/
theorem sum_map_eq_const {α : Type*} (l : List α) (g : α → ℕ) (c : ℕ) (h : ∀ a ∈ l, g a = c) :
    (l.map g).sum = l.length * c := by
  rw [List.map_congr_left h, List.map_const', List.sum_replicate, smul_eq_mul]

/-- Leaf case of the invariants. -/
theorem QGood_leaf (hk : 1 ≤ k) {f m x i : ℕ} {cov : Bool} (hm : k ≤ m)
    (hx : x = 1 ∨ x = 2 * m) : QGood k R f m x i cov := by
  have hx1 : 1 ≤ x := by omega
  have hx2 : x ≤ 2 * m := by omega
  rw [QGood, QF_of_le hm, dF_of_le hm]
  refine ⟨?_, by simp, ?_, ?_, by simp [stars]⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    refine ⟨by simp, (show Fixed k _ from ?_).letters, by simp [stars]⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    exact ⟨_, hc, leafVal_range hk hx1 hx2⟩
  · intro _ x' hx'1 hx'2 hadj
    rw [LF_of_le hm]
    rcases hadj with h | h
    · subst h; exact leaf_cross hk hx1 hx'2
    · subst h; exact (leaf_cross hk hx'1 hx2).symm
  · intro _ p hp
    simp only [List.mem_singleton] at hp
    subst hp
    rw [hit_single]
    rcases hx with rfl | rfl
    · exact leafVal_one hk hm
    · exact leafVal_two_m hk hm

/-- Block membership: an ordinary word (`isQ = false`) or a pattern of either flag. -/
def blk (k : ℕ) (R : ℕ → Bool) (f : ℕ) (isQ : Bool) (s a i : ℕ) (u : List (Option ℕ)) : Prop :=
  if isQ then ∃ c, u ∈ QF k R f s a i c else u ∈ LF k R f s a i

/-- Adjacency of two inputs. -/
def Nb (a a' : ℕ) : Prop := a + 1 = a' ∨ a' + 1 = a

/-- Hypothesis package: `QGood` holds for every admissible extremal node at fuel `f`. -/
def AllGood (k : ℕ) (R : ℕ → Bool) (f : ℕ) : Prop :=
  ∀ m x i (cov : Bool), 1 ≤ m → k ≤ m + f → (x = 1 ∨ x = 2 * m) → (cov = true → 2 ≤ m) →
    QGood k R f m x i cov

theorem blk_length (hk : 1 ≤ k) {f : ℕ} (hg : AllGood k R f) {isQ : Bool} {s a i : ℕ}
    {u : List (Option ℕ)} (hs : 2 ≤ s) (hks : k ≤ s + f) (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * s)
    (hQ : isQ = true → (a = 1 ∨ a = 2 * s)) (hu : blk k R f isQ s a i u) :
    u.length = dF k f s ∧ Letters k u ∧ stars u ≤ d k 4 := by
  unfold blk at hu
  cases isQ with
  | true =>
    obtain ⟨c, hc⟩ := hu
    exact (hg s a i c (by omega) hks (hQ rfl) (fun _ => hs)).1 u hc
  | false =>
    simp only [Bool.false_eq_true, if_false] at hu
    have h := ((L_props (R := R) hk f s a i (by omega) hks ha1 ha2).1 u hu)
    refine ⟨h.1, h.2.letters, ?_⟩
    rw [h.2.stars_zero]; exact Nat.zero_le _

/-- Two blocks on the same side with adjacent inputs, not both patterns, are separated. -/
theorem blk_cross (hk : 1 ≤ k) {f : ℕ} (hg : AllGood k R f) {isQ isQ' : Bool} {s a a' i : ℕ}
    (hs : 2 ≤ s) (hks : k ≤ s + f) (ha1 : 1 ≤ a) (ha2 : a ≤ 2 * s) (ha1' : 1 ≤ a')
    (ha2' : a' ≤ 2 * s) (hQ : isQ = true → (a = 1 ∨ a = 2 * s))
    (hQ' : isQ' = true → (a' = 1 ∨ a' = 2 * s)) (hnb : Nb a a') (hnot : ¬ (isQ = true ∧ isQ' = true))
    {u v : List (Option ℕ)} (hu : blk k R f isQ s a i u) (hv : blk k R f isQ' s a' i v) :
    lsep k u v := by
  unfold blk at hu hv
  unfold Nb at hnb
  cases isQ with
  | true =>
    cases isQ' with
    | true => exact absurd ⟨rfl, rfl⟩ hnot
    | false =>
      obtain ⟨c, hc⟩ := hu
      simp only [Bool.false_eq_true, if_false] at hv
      exact (hg s a i c (by omega) hks (hQ rfl) (fun _ => hs)).2.2.1 hs a' ha1' ha2' hnb u hc v hv
  | false =>
    simp only [Bool.false_eq_true, if_false] at hu
    cases isQ' with
    | true =>
      obtain ⟨c, hc⟩ := hv
      exact lsep_symm ((hg s a' i c (by omega) hks (hQ' rfl) (fun _ => hs)).2.2.1 hs a ha1 ha2
        (by omega) v hc u hu)
    | false =>
      simp only [Bool.false_eq_true, if_false] at hv
      rcases hnb with h | h
      · subst h
        exact (L_props (R := R) hk f s a i (by omega) hks ha1 ha2).2.2.2 ha2' u hu v hv
      · subst h
        exact lsep_symm ((L_props (R := R) hk f s a' i (by omega) hks ha1' (by omega)).2.2.2 ha2 v hv u hu)

/-- Decomposition of a branch into a left block and a right block. -/
theorem mem_branch_blk {f m a b i : ℕ} {p : List (Option ℕ)}
    (hp : p ∈ branch k R f m a b i (QF k R f)) :
    ∃ u v, p = u ++ v ∧ blk k R f (ext (m + 1) a) (m + 1) a i u ∧
      blk k R f (!ext (m + 1) a) (2 * m) b (i + dF k f (m + 1)) v ∧
      (ext (m + 1) a = false → ∃ w ∈ LF k R f (m + 1) a i, u = w ∧ v ∈ QF k R f (2 * m) b
        (i + dF k f (m + 1)) (hit k w)) ∧
      (ext (m + 1) a = true → ∃ w ∈ LF k R f (2 * m) b (i + dF k f (m + 1)), v = w ∧
        u ∈ QF k R f (m + 1) a i (hit k w)) := by
  cases he : ext (m + 1) a with
  | true =>
    obtain ⟨w, hw, v, hv, rfl⟩ := (mem_branch_ext he).mp hp
    refine ⟨v, w, rfl, ?_, ?_, by simp, fun _ => ⟨w, hw, rfl, hv⟩⟩
    · simp only [blk, if_true]; exact ⟨_, hv⟩
    · simpa [blk] using hw
  | false =>
    obtain ⟨w, hw, v, hv, rfl⟩ := (mem_branch_int he).mp hp
    refine ⟨w, v, rfl, ?_, ?_, fun _ => ⟨w, hw, rfl, hv⟩, by simp⟩
    · simpa [blk] using hw
    · simp only [blk, Bool.not_false, if_true]; exact ⟨_, hv⟩

theorem mem_prod_blk {f m a b i : ℕ} {p : List (Option ℕ)}
    (hp : p ∈ prod (LF k R f (m + 1) a i) (LF k R f (2 * m) b (i + dF k f (m + 1)))) :
    ∃ u v, p = u ++ v ∧ blk k R f false (m + 1) a i u ∧
      blk k R f false (2 * m) b (i + dF k f (m + 1)) v := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_prod.mp hp
  exact ⟨u, v, rfl, by simpa [blk] using hu, by simpa [blk] using hv⟩

/-- Generic separation of two two-block words. -/
theorem lsep_of_blocks {u v u' v' : List (Option ℕ)} (hl : u.length = u'.length)
    (h : lsep k u u' ∨ lsep k v v') : lsep k (u ++ v) (u' ++ v') := by
  rcases h with h | h
  · exact lsep_append_left _ _ hl h
  · exact lsep_append_right hl h


/-- Separation of two lists of two-block words when one side has adjacent inputs. -/
theorem cross_blocks (hk : 1 ≤ k) {f m : ℕ} (hg : AllGood k R f) (hm : 1 ≤ m)
    (hkf : k ≤ m + 1 + f) {A A' : List (List (Option ℕ))} {qa qb qa' qb' : Bool}
    {a b a' b' i : ℕ}
    (hA : ∀ p ∈ A, ∃ u v, p = u ++ v ∧ blk k R f qa (m + 1) a i u ∧
      blk k R f qb (2 * m) b (i + dF k f (m + 1)) v)
    (hA' : ∀ p ∈ A', ∃ u v, p = u ++ v ∧ blk k R f qa' (m + 1) a' i u ∧
      blk k R f qb' (2 * m) b' (i + dF k f (m + 1)) v)
    (ha : 1 ≤ a ∧ a ≤ 2 * (m + 1)) (hb : 1 ≤ b ∧ b ≤ 2 * (2 * m))
    (ha' : 1 ≤ a' ∧ a' ≤ 2 * (m + 1)) (hb' : 1 ≤ b' ∧ b' ≤ 2 * (2 * m))
    (hqa : qa = true → (a = 1 ∨ a = 2 * (m + 1))) (hqb : qb = true → (b = 1 ∨ b = 2 * (2 * m)))
    (hqa' : qa' = true → (a' = 1 ∨ a' = 2 * (m + 1)))
    (hqb' : qb' = true → (b' = 1 ∨ b' = 2 * (2 * m)))
    (h : (Nb a a' ∧ ¬ (qa = true ∧ qa' = true)) ∨ (Nb b b' ∧ ¬ (qb = true ∧ qb' = true))) :
    Cross k A A' := by
  intro p hp p' hp'
  obtain ⟨u, v, rfl, hu, hv⟩ := hA p hp
  obtain ⟨u', v', rfl, hu', hv'⟩ := hA' p' hp'
  have hks1 : k ≤ (m + 1) + f := by omega
  have hks2 : k ≤ 2 * m + f := by omega
  have l1 := (blk_length hk hg (by omega) hks1 ha.1 ha.2 hqa hu).1
  have l2 := (blk_length hk hg (by omega) hks1 ha'.1 ha'.2 hqa' hu').1
  refine lsep_of_blocks (l1.trans l2.symm) ?_
  rcases h with ⟨hn, hq⟩ | ⟨hn, hq⟩
  · exact Or.inl (blk_cross hk hg (by omega) hks1 ha.1 ha.2 ha'.1 ha'.2 hqa hqa' hn hq hu hu')
  · exact Or.inr (blk_cross hk hg (by omega) hks2 hb.1 hb.2 hb'.1 hb'.2 hqb hqb' hn hq hv hv')

theorem pairwise_dep_right {n : ℕ} {W : List (List (Option ℕ))}
    {F : List (Option ℕ) → List (List (Option ℕ))} (hW : W.Pairwise (lsep k))
    (hF : ∀ w ∈ W, (F w).Pairwise (lsep k)) (hlen : ∀ w ∈ W, ∀ v ∈ F w, v.length = n) :
    (W.flatMap fun w => (F w).map fun v => v ++ w).Pairwise (lsep k) := by
  rw [List.pairwise_flatMap]
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (hF w hw).imp_of_mem fun {v v'} hv hv' h =>
      lsep_append_left _ _ ((hlen w hw v hv).trans (hlen w hw v' hv').symm) h
  · refine hW.imp_of_mem fun {w w'} hw hw' h => ?_
    intro x hx y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hy
    exact lsep_append_right ((hlen w hw v hv).trans (hlen w' hw' v' hv').symm) h

theorem pairwise_dep_left {n : ℕ} {W : List (List (Option ℕ))}
    {F : List (Option ℕ) → List (List (Option ℕ))} (hW : W.Pairwise (lsep k))
    (hF : ∀ w ∈ W, (F w).Pairwise (lsep k)) (hlen : ∀ w ∈ W, w.length = n) :
    (W.flatMap fun w => (F w).map fun v => w ++ v).Pairwise (lsep k) := by
  rw [List.pairwise_flatMap]
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (hF w hw).imp fun h => lsep_append_right rfl h
  · refine hW.imp_of_mem fun {w w'} hw hw' h => ?_
    intro x hx y hy
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v', -, rfl⟩ := List.mem_map.mp hy
    exact lsep_append_left _ _ ((hlen w hw).trans (hlen w' hw').symm) h

theorem weight_dep (rev : Bool) {c : ℕ} {W : List (List (Option ℕ))}
    {F : List (Option ℕ) → List (List (Option ℕ))} (hW : ∀ w ∈ W, stars w = 0)
    (hF : ∀ w ∈ W, ((F w).map fun p => 2 ^ stars p).sum = c) :
    ((W.flatMap fun w => (F w).map fun v => if rev then v ++ w else w ++ v).map
      fun p => 2 ^ stars p).sum = W.length * c := by
  rw [sum_map_flatMap]
  refine sum_map_eq_const _ _ _ fun w hw => ?_
  rw [List.map_map, ← hF w hw]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  cases rev <;> simp [stars_append, hW w hw]

/-- Properties of a single branch of an unfreed node. -/
theorem branch_good (hk : 1 ≤ k) {f m a b i : ℕ} (hg : AllGood k R f) (hm : 1 ≤ m)
    (hkf : k ≤ m + 1 + f) (ha : 1 ≤ a ∧ a ≤ 2 * (m + 1)) (hb : 1 ≤ b ∧ b ≤ 2 * (2 * m))
    (hcons : ext (m + 1) a = false → (b = 1 ∨ b = 2 * (2 * m))) :
    (∀ p ∈ branch k R f m a b i (QF k R f),
      p.length = dF k f (m + 1) + dF k f (2 * m) ∧ Letters k p ∧ stars p ≤ d k 4 ∧
      hit k p = true) ∧
    (branch k R f m a b i (QF k R f)).Pairwise (lsep k) ∧
    ((branch k R f m a b i (QF k R f)).map fun p => 2 ^ stars p).sum =
      2 ^ (dF k f (m + 1) - 1) * 2 ^ (dF k f (2 * m) - 1) := by
  have hks1 : k ≤ (m + 1) + f := by omega
  have hks2 : k ≤ 2 * m + f := by omega
  set i' := i + dF k f (m + 1)
  cases he : ext (m + 1) a with
  | true =>
    have hae : a = 1 ∨ a = 2 * (m + 1) := ext_eq_true.mp he
    obtain ⟨Llen, Lc, Lp, -⟩ := L_props (R := R) hk f (2 * m) b i' (by omega) hks2 hb.1 hb.2
    have hQ := fun c => hg (m + 1) a i c (by omega) hks1 hae (fun _ => by omega)
    have hbr : branch k R f m a b i (QF k R f) = (LF k R f (2 * m) b i').flatMap fun w =>
        (QF k R f (m + 1) a i (hit k w)).map fun v => v ++ w := by
      simp [branch, he, i']
    rw [hbr]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨w, hw, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      obtain ⟨vl, vL, vs⟩ := (hQ (hit k w)).1 v hv
      refine ⟨by simp [vl, (Llen w hw).1, Nat.add_comm], vL.append (Llen w hw).2.letters, ?_, ?_⟩
      · rw [stars_append, (Llen w hw).2.stars_zero]; omega
      · rw [hit_append]
        cases hw' : hit k w
        · simp [(hQ false).2.2.2.1 rfl v (by simpa [hw'] using hv)]
        · simp
    · exact pairwise_dep_right Lp (fun w _ => (hQ (hit k w)).2.1)
        (fun w _ v hv => ((hQ (hit k w)).1 v hv).1)
    · have := weight_dep true (W := LF k R f (2 * m) b i')
        (F := fun w => QF k R f (m + 1) a i (hit k w)) (c := 2 ^ (dF k f (m + 1) - 1))
        (fun w hw => (Llen w hw).2.stars_zero) (fun w _ => (hQ (hit k w)).2.2.2.2)
      simp only [if_true] at this
      rw [this, Lc, Nat.mul_comm]
  | false =>
    have hbe := hcons he
    obtain ⟨Llen, Lc, Lp, -⟩ := L_props (R := R) hk f (m + 1) a i (by omega) hks1 ha.1 ha.2
    have hQ := fun c => hg (2 * m) b i' c (by omega) hks2 hbe (fun _ => by omega)
    have hbr : branch k R f m a b i (QF k R f) = (LF k R f (m + 1) a i).flatMap fun w =>
        (QF k R f (2 * m) b i' (hit k w)).map fun v => w ++ v := by
      simp [branch, he, i']
    rw [hbr]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨w, hw, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      obtain ⟨vl, vL, vs⟩ := (hQ (hit k w)).1 v hv
      refine ⟨by simp [vl, (Llen w hw).1], (Llen w hw).2.letters.append vL, ?_, ?_⟩
      · rw [stars_append, (Llen w hw).2.stars_zero]; omega
      · rw [hit_append]
        cases hw' : hit k w
        · simp [(hQ false).2.2.2.1 rfl v (by simpa [hw'] using hv)]
        · simp
    · exact pairwise_dep_left Lp (fun w _ => (hQ (hit k w)).2.1) (fun w hw => (Llen w hw).1)
    · have := weight_dep false (W := LF k R f (m + 1) a i)
        (F := fun w => QF k R f (2 * m) b i' (hit k w)) (c := 2 ^ (dF k f (2 * m) - 1))
        (fun w hw => (Llen w hw).2.stars_zero) (fun w _ => (hQ (hit k w)).2.2.2.2)
      simp only [Bool.false_eq_true, if_false] at this
      rw [this, Lc]


theorem mem_LF_blk {f m x i : ℕ} (h : ¬ k ≤ m) {u : List (Option ℕ)}
    (hu : u ∈ LF k R (f + 1) m x i) :
    ∃ a b, ((a = x ∧ b = 2 * x) ∨ (a = x + 2 ∧ b = 2 * x - 1)) ∧
      ∃ u1 u2, u = u1 ++ u2 ∧ blk k R f false (m + 1) a i u1 ∧
        blk k R f false (2 * m) b (i + dF k f (m + 1)) u2 := by
  rw [LF_succ_of_lt h] at hu
  rcases List.mem_append.mp hu with hu | hu
  · exact ⟨x, 2 * x, Or.inl ⟨rfl, rfl⟩, mem_prod_blk hu⟩
  · exact ⟨x + 2, 2 * x - 1, Or.inr ⟨rfl, rfl⟩, mem_prod_blk hu⟩

/-- **Invariants (I1)–(I3)**, lengths, star bound and weight identity for every fuel. -/
theorem allGood (hk : 1 ≤ k) : ∀ f, AllGood k R f := by
  intro f
  induction f with
  | zero =>
    intro m x i cov hm hkm hx _
    exact QGood_leaf hk (by omega) hx
  | succ f ih =>
    intro m x i cov hm hkm hx hcov
    by_cases hle : k ≤ m
    · exact QGood_leaf hk hle hx
    have hks1 : k ≤ (m + 1) + f := by omega
    have hks2 : k ≤ 2 * m + f := by omega
    have hdm : dF k (f + 1) m = dF k f (m + 1) + dF k f (2 * m) := dF_succ_of_lt hle
    have p1 := dF_pos k f (m + 1)
    have p2 := dF_pos k f (2 * m)
    cases cov with
    | true =>
      have hm2 := hcov rfl
      set y := if x = 1 then 3 else 2 * m with hy
      have hy1 : 1 ≤ y ∧ y ≤ 2 * (m + 1) := by
        rw [hy]; split_ifs <;> omega
      obtain ⟨Llen, Lc, Lp, -⟩ := L_props (R := R) hk f (m + 1) y i (by omega) hks1 hy1.1 hy1.2
      have hd2 : dF k f (2 * m) ≤ d k 4 := by
        rw [dF_eq_d (by omega) hks2]; exact d_antitone (by norm_num) (by omega)
      unfold QGood
      rw [QF_succ_true hle, hdm]
      refine ⟨?_, ?_, ?_, by simp, ?_⟩
      · intro p hp
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
        refine ⟨by simp [(Llen w hw).1], (Llen w hw).2.letters.append ?_, ?_⟩
        · intro c hc
          exact Or.inl (List.eq_of_mem_replicate hc)
        · rw [stars_append, (Llen w hw).2.stars_zero, stars_replicate_none]; omega
      · rw [List.pairwise_map]
        exact Lp.imp_of_mem fun {w w'} hw hw' h =>
          lsep_append_left _ _ ((Llen w hw).1.trans (Llen w' hw').1.symm) h
      · intro _ x' hx'1 hx'2 hnb p hp u hu
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
        obtain ⟨a', b', hab, u1, u2, rfl, hu1, -⟩ := mem_LF_blk hle hu
        have hu1l := (blk_length hk ih (by omega) hks1 (by omega) (by omega)
          (fun h => by simp at h) hu1).1
        refine lsep_append_left _ _ ((Llen w hw).1.trans hu1l.symm) ?_
        have hwb : blk k R f false (m + 1) y i w := by simpa [blk] using hw
        refine blk_cross hk ih (by omega) hks1 hy1.1 hy1.2 (by omega) (by omega)
          (fun h => by simp at h) (fun h => by simp at h) ?_ (by simp) hwb hu1
        unfold Nb; rw [hy]; split_ifs <;> omega
      · rw [List.map_map]
        have : ∀ w ∈ LF k R f (m + 1) y i,
            ((fun p => 2 ^ stars p) ∘ fun w => w ++ List.replicate (dF k f (2 * m)) none) w =
              2 ^ dF k f (2 * m) := by
          intro w hw
          simp [stars_append, (Llen w hw).2.stars_zero, stars_replicate_none]
        rw [sum_map_eq_const _ _ _ this, Lc, ← pow_add]
        congr 1; omega
    | false =>
      have hx1 : 1 ≤ x ∧ x ≤ 2 * m := by omega
      -- the two branches
      have hc1 : ext (m + 1) x = false → (2 * x = 1 ∨ 2 * x = 2 * (2 * m)) := by
        intro h; simp [ext] at h; omega
      have hc2 : ext (m + 1) (x + 2) = false → (2 * x - 1 = 1 ∨ 2 * x - 1 = 2 * (2 * m)) := by
        intro h; simp [ext] at h; omega
      obtain ⟨B1, B1p, B1w⟩ := branch_good (R := R) (i := i) hk ih hm (by omega)
        (a := x) (b := 2 * x) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hc1
      obtain ⟨B2, B2p, B2w⟩ := branch_good (R := R) (i := i) hk ih hm (by omega)
        (a := x + 2) (b := 2 * x - 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hc2
      have hqa : ∀ a, ext (m + 1) a = true → (a = 1 ∨ a = 2 * (m + 1)) :=
        fun a h => ext_eq_true.mp h
      have hqb1 : (!ext (m + 1) x) = true → (2 * x = 1 ∨ 2 * x = 2 * (2 * m)) := by
        intro h; exact hc1 (by simpa using h)
      have hqb2 : (!ext (m + 1) (x + 2)) = true → (2 * x - 1 = 1 ∨ 2 * x - 1 = 2 * (2 * m)) := by
        intro h; exact hc2 (by simpa using h)
      have hb1 := fun p (hp : p ∈ branch k R f m x (2 * x) i (QF k R f)) =>
        let ⟨u, v, e, hu, hv, _⟩ := mem_branch_blk hp; (⟨u, v, e, hu, hv⟩ :
          ∃ u v, p = u ++ v ∧ blk k R f (ext (m + 1) x) (m + 1) x i u ∧
            blk k R f (!ext (m + 1) x) (2 * m) (2 * x) (i + dF k f (m + 1)) v)
      have hb2 := fun p (hp : p ∈ branch k R f m (x + 2) (2 * x - 1) i (QF k R f)) =>
        let ⟨u, v, e, hu, hv, _⟩ := mem_branch_blk hp; (⟨u, v, e, hu, hv⟩ :
          ∃ u v, p = u ++ v ∧ blk k R f (ext (m + 1) (x + 2)) (m + 1) (x + 2) i u ∧
            blk k R f (!ext (m + 1) (x + 2)) (2 * m) (2 * x - 1) (i + dF k f (m + 1)) v)
      have hnotb : ¬ ((!ext (m + 1) x) = true ∧ (!ext (m + 1) (x + 2)) = true) := by
        rintro ⟨h1, h2⟩
        simp [ext] at h1 h2; omega
      unfold QGood
      rw [QF_succ_false hle, hdm]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨h1, h2, h3, -⟩ := B1 p hp; exact ⟨h1, h2, h3⟩
        · obtain ⟨h1, h2, h3, -⟩ := B2 p hp; exact ⟨h1, h2, h3⟩
      · refine pairwise_append_of_cross B1p B2p ?_
        refine cross_blocks hk ih hm (by omega) hb1 hb2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (hqa _) hqb1 (hqa _) hqb2 ?_
        right; exact ⟨by unfold Nb; omega, hnotb⟩
      · intro hm2 x' hx'1 hx'2 hnb
        have hL : ∀ a' b', ((a' = x' ∧ b' = 2 * x') ∨ (a' = x' + 2 ∧ b' = 2 * x' - 1)) →
            ∀ (a b : ℕ) (qa : Bool), (a = x ∧ b = 2 * x) ∨ (a = x + 2 ∧ b = 2 * x - 1) →
            Nb a a' ∨ Nb b b' := by
          intro a' b' h' a b _ h
          unfold Nb
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        intro p hp u hu
        obtain ⟨a', b', hab', u1, u2, rfl, hu1, hu2⟩ := mem_LF_blk hle hu
        have hU : ∀ p' ∈ [u1 ++ u2], ∃ u v, p' = u ++ v ∧ blk k R f false (m + 1) a' i u ∧
            blk k R f false (2 * m) b' (i + dF k f (m + 1)) v := by
          intro p' hp'
          simp only [List.mem_singleton] at hp'
          exact ⟨u1, u2, hp', hu1, hu2⟩
        have ha' : 1 ≤ a' ∧ a' ≤ 2 * (m + 1) := by omega
        have hb' : 1 ≤ b' ∧ b' ≤ 2 * (2 * m) := by omega
        rcases List.mem_append.mp hp with hp | hp
        · refine cross_blocks hk ih hm (by omega) hb1 hU ⟨by omega, by omega⟩
            ⟨by omega, by omega⟩ ha' hb' (hqa _) hqb1 (fun h => by simp at h)
            (fun h => by simp at h) ?_ p hp _ (List.mem_singleton_self _)
          rcases hL a' b' hab' x (2 * x) true (Or.inl ⟨rfl, rfl⟩) with h | h
          · exact Or.inl ⟨h, by simp⟩
          · exact Or.inr ⟨h, by simp⟩
        · refine cross_blocks hk ih hm (by omega) hb2 hU ⟨by omega, by omega⟩
            ⟨by omega, by omega⟩ ha' hb' (hqa _) hqb2 (fun h => by simp at h)
            (fun h => by simp at h) ?_ p hp _ (List.mem_singleton_self _)
          rcases hL a' b' hab' (x + 2) (2 * x - 1) true (Or.inr ⟨rfl, rfl⟩) with h | h
          · exact Or.inl ⟨h, by simp⟩
          · exact Or.inr ⟨h, by simp⟩
      · intro _ p hp
        rcases List.mem_append.mp hp with hp | hp
        exacts [(B1 p hp).2.2.2, (B2 p hp).2.2.2]
      · rw [List.map_append, List.sum_append, B1w, B2w, ← pow_add, ← two_mul, ← pow_succ']
        congr 1; omega

end InfoTheory.PaperProofs.ShannonCapacityOddCycleComplementsSupport.Subtree
