import InfoTheory.PaperProofs.StationarySecretKeySupport.Snapshots

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

/-! Exactly the information available in a snapshot, terminal by terminal.
An equality of records means equality of all the entries already acquired. -/

def rememberBefore {I A : Type} (t : I → ℕ) (k : ℕ) (x : I → A) (i : I) : Option A :=
  if t i < k then some (x i) else none

theorem before_eq {I A : Type} (t : I → ℕ) (k : ℕ) (x y : I → A) :
    rememberBefore t k x = rememberBefore t k y ↔ ∀ i, t i < k → x i = y i := by
  constructor
  · intro h i hi
    simpa [rememberBefore, hi] using congrFun h i
  · intro h
    funext i
    by_cases g : t i < k
    · simp [rememberBefore,g,h i g]
    · simp [rememberBefore,g]

/- An encoding with a common alphabet across the different terminals. -/
open Classical in
abbrev Bits (V : Type) [Fintype V] := Fintype.card (V → Bool)
open Classical in
def identify {V X : Type} [Fintype V] (f : V → X) (v : V) : Fin (Bits V) :=
  Fintype.equivFin (V → Bool) (fun w => decide (f v = f w))

theorem identify_eq {V X : Type} [Fintype V] (f : V → X) (v w : V) :
    identify f v = identify f w ↔ f v = f w := by
  classical
  unfold identify
  rw [Equiv.apply_eq_iff_eq]
  constructor
  · intro h
    simpa using congrFun h w
  · intro h
    simp [h]

variable {J : Source} {n b : ℕ} (B : Block J n)

def publicMemory (k : ℕ) (w : Deck B b) :=
  rememberBefore (fun t : Fin B.rounds => n*b+t.val) k (wires B w)

def localMemory (hn : 0 < n) (i : Fin J.m) (k : ℕ) (w : Deck B b) :=
  (rememberBefore (fun s : Fin b × Fin n => whenRead s.1 s.2) k
    (fun s => ((w.1 s.1).1 s.2).1 i),
    rememberBefore (fun a : Fin b => whenRead a (⟨0,hn⟩ : Fin n)) k
      (fun a => (w.1 a).2 i),publicMemory B k w)

def wireMemory (k : ℕ) (w : Deck B b) :=
  (rememberBefore (fun s : Fin b × Fin n => whenRead s.1 s.2) k
    (fun s => ((w.1 s.1).1 s.2).2),
    rememberBefore (fun t : Fin B.rounds => n*b+t.val) k
      (fun t => (w.2 t).2), publicMemory B k w)

def localTag (hn : 0 < n) (i : Fin J.m) : Point B b → Fin (Bits (Point B b)) :=
  identify (fun r : Point B b => (r.1,localMemory B hn i r.1.val r.2))

def wireTag : Point B b → Fin (Bits (Point B b)) :=
  identify (fun r : Point B b => (r.1,wireMemory B r.1.val r.2))

theorem local_tag (hn : 0 < n) (i : Fin J.m) (x y : Point B b) :
    localTag B hn i x = localTag B hn i y ↔ x.1 = y.1 ∧
      localMemory B hn i x.1.val x.2 = localMemory B hn i y.1.val y.2 := by
  rw [localTag,identify_eq,Prod.mk.injEq]

theorem wire_tag (x y : Point B b) :
    wireTag B x = wireTag B y ↔ x.1 = y.1 ∧
      wireMemory B x.1.val x.2 = wireMemory B y.1.val y.2 := by
  rw [wireTag,identify_eq,Prod.mk.injEq]

theorem full_local (hn : 0 < n) (i : Fin J.m) {k : ℕ} {w v : Deck B b}
    (h : localMemory B hn i k w = localMemory B hn i k v) (hk : n*b ≤ k) (a : Fin b) :
    data B i (stamp B (w.1 a)) = data B i (stamp B (v.1 a)) ∧
    (w.1 a).2 i = (v.1 a).2 i ∧
    ∀ l (_hl : l ≤ B.rounds), n*b + l ≤ k →
      transcript B (stamp B (w.1 a)) l = transcript B (stamp B (v.1 a)) l := by
  simp only [localMemory,publicMemory,Prod.mk.injEq,before_eq] at h
  refine ⟨funext fun j => h.1 (a,j) ((read_lt a j).trans_le hk),
    h.2.1 a ((read_lt a _).trans_le hk),?_⟩
  intro l hl ht
  funext t
  rw [← sample_prefix B _ l B.rounds hl,← sample_prefix B (stamp B (v.1 a)) l B.rounds hl]
  exact congrFun (h.2.2 (Fin.castLE hl t) (by simp; omega)) a

theorem local_sends (hn : 0 < n) (i : Fin J.m) {k : ℕ} {w v : Deck B b}
    (h : localMemory B hn i k w = localMemory B hn i k v) :
    talk B k w i = talk B k v i := by
  unfold talk
  by_cases hk : n*b ≤ k ∧ k < n*b+B.rounds
  · let t : Fin B.rounds := ⟨k-n*b,by omega⟩
    simp only [hk]
    funext a
    obtain ⟨u,d,g⟩ := full_local B hn i h hk.1 a
    have z := g t.val t.isLt.le (by dsimp [t]; omega)
    change some (wires B w t a i) = some (wires B v t a i)
    rw [wires,wires,sample_send,sample_send,u,z]
    exact congrArg some (congrArg (fun r => B.send _ _ _ r _) d)
  · simp [hk]

def outs (i : Fin J.m) (w : Deck B b) : Fin b → Fin B.k :=
  fun a => estimate B i (stamp B (w.1 a))

theorem local_reads (hn : 0 < n) (i : Fin J.m) {w v : Deck B b}
    (h : localMemory B hn i (n*b+B.rounds) w = localMemory B hn i (n*b+B.rounds) v) :
    outs B i w = outs B i v := by
  funext a
  obtain ⟨u,d,g⟩ := full_local B hn i h (by omega) a
  unfold outs estimate
  rw [u,g B.rounds le_rfl le_rfl]
  exact congrArg (fun r => B.decode _ _ r _) d

theorem public_step (k : ℕ) (w v : Deck B b) (u z : Input B)
    (h : publicMemory B k w = publicMemory B k v) (t : talk B k w = talk B k v) :
    publicMemory B (k+1) (freshDeck B k w u) = publicMemory B (k+1) (freshDeck B k v z) := by
  unfold publicMemory at *
  rw [before_eq] at *
  intro j hj
  rw [fresh_wires _ _ _ _ (by omega),fresh_wires _ _ _ _ (by omega)]
  rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with e | a
  · rw [← e] at t
    funext l i
    simpa only [talk_at,Option.some.injEq] using congrFun (congrFun t i) l
  · exact h _ a

theorem local_step (hn : 0 < n) (i : Fin J.m) (k : ℕ) (w v : Deck B b) (u z : Input B)
    (h : localMemory B hn i k w = localMemory B hn i k v) (t : talk B k w = talk B k v)
    (x : u.1.1 i = z.1.1 i) (c : u.2 i = z.2 i) :
    localMemory B hn i (k+1) (freshDeck B k w u) =
      localMemory B hn i (k+1) (freshDeck B k v z) := by
  simp only [localMemory,Prod.mk.injEq,before_eq] at h ⊢
  refine ⟨?_,?_,public_step B k w v u z h.2.2 t⟩
  · rintro ⟨a,j⟩ g
    rw [at_read,at_read]
    by_cases e : whenRead a j = k
    · simpa only [e,↓reduceIte] using x
    · simpa only [e,↓reduceIte] using h.1 (a,j) (by dsimp at g ⊢; omega)
  · intro a g
    let j : Fin n := ⟨0,hn⟩
    rw [at_coin _ _ _ _ _ j rfl,at_coin _ _ _ _ _ j rfl]
    by_cases e : whenRead a j = k
    · simpa only [e,↓reduceIte] using c
    · simp only [e,↓reduceIte]
      exact h.2.1 a (by change whenRead a j < k; change whenRead a j < k+1 at g; omega)

theorem wire_step (k : ℕ) (w v : Deck B b) (u z : Input B) (hk : k < n*b+B.rounds) :
    wireMemory B (k+1) (freshDeck B k w u) = wireMemory B (k+1) (freshDeck B k v z) ↔
    wireMemory B k w = wireMemory B k v ∧ u.1.2 = z.1.2 ∧ talk B k w = talk B k v := by
  constructor
  · intro h
    simp only [wireMemory, publicMemory, Prod.mk.injEq, before_eq] at h ⊢
    have tel (t : Fin B.rounds) (ht : n*b+t.val ≤ k) : wires B w t = wires B v t := by
      have a := h.2.2 t (by omega)
      rw [fresh_wires _ _ _ _ (by omega),fresh_wires _ _ _ _ (by omega)] at a
      exact a
    refine ⟨⟨?_,?_,fun t ht => tel t ht.le⟩,?_,talk_agree B k w v (fun t ht => tel t ht.le)⟩
    · rintro ⟨a,j⟩ g
      have d := h.1 (a,j) (Nat.lt_succ_of_lt g)
      simpa only [at_read,ne_of_lt g,↓reduceIte] using d
    · intro j g
      have d := h.2.1 j (Nat.lt_succ_of_lt g)
      simpa only [at_extra (b := b) B _ _ k _ (by omega),ne_of_lt g,↓reduceIte] using d
    · by_cases a : k < n*b
      · let d := finProdFinEquiv.symm (⟨k,a⟩ : Fin (n*b))
        have e : whenRead d.2 d.1 = k := by
          simp only [d,whenRead,Prod.mk.eta,Equiv.apply_symm_apply]
        have t := h.1 (d.2,d.1) (by simp [e])
        simpa only [at_read,e,↓reduceIte] using t
      · let j : Fin B.rounds := ⟨k-n*b,by omega⟩
        have e : n*b+j.val = k := by dsimp [j]; omega
        have t := h.2.1 j (by omega)
        simpa only [at_extra (b := b) B _ _ k _ (by omega),e,↓reduceIte] using t
  · rintro ⟨h,x,t⟩
    simp only [wireMemory,Prod.mk.injEq,before_eq] at h ⊢
    refine ⟨?_,?_,public_step B k w v u z h.2.2 t⟩
    · rintro ⟨a,j⟩ g
      rw [at_read,at_read]
      by_cases e : whenRead a j = k
      · simpa only [e,↓reduceIte] using x
      · simpa only [e,↓reduceIte] using h.1 (a,j) (by dsimp at g ⊢; omega)
    · intro j g
      rw [at_extra (b := b) B _ _ k _ (by omega),at_extra (b := b) B _ _ k _ (by omega)]
      by_cases e : n*b+j.val = k
      · simpa only [e,↓reduceIte] using x
      · simpa only [e,↓reduceIte] using h.2.1 j (by omega)

theorem local_empty (hn : 0 < n) (i : Fin J.m) (w v : Deck B b) :
    localMemory B hn i 0 w = localMemory B hn i 0 v := by
  simp [localMemory, publicMemory, before_eq]

theorem wire_empty (w v : Deck B b) : wireMemory B 0 w = wireMemory B 0 v := by
  simp [wireMemory, publicMemory,before_eq]

theorem wire_safe (x y : Snapshot B b)
    (h : copies b (eve B) x.1 = copies b (eve B) y.1) (d : x.2 = y.2) :
    wireMemory B (n*b+B.rounds) (trim B x) = wireMemory B (n*b+B.rounds) (trim B y) := by
  simp only [wireMemory,publicMemory,Prod.mk.injEq,before_eq]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a,j⟩ _
    exact congrFun (congrArg Prod.fst (congrFun h a)) j
  · intro t _
    simp [trim,d]
  · intro t _
    funext a
    simp only [wires,trim,sample_same]
    exact congrFun (congrArg Prod.snd (congrFun h a)) t

run_cmd do
  for result in #[``before_eq,
      ``identify_eq,
      ``local_tag,
      ``wire_tag,
      ``full_local,
      ``local_sends,
      ``local_reads,
      ``public_step,
      ``local_step,
      ``wire_step,
      ``local_empty,
      ``wire_empty,
      ``wire_safe] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
