module
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Find

@[expose] public section

section
/-! Cyclic symbol-pair weights and systematic codes. The word length is an explicit predicate, not a dependent index. -/
namespace InfoTheory.PaperProofs.SymbolPairFCC

abbrev Word := List Bool

def bit : Bool → ℕ
  | true => 1
  | false => 0

def edge (a b : Bool) := bit (a || b)

def walk (a : Bool) : Word → ℕ
  | [] => 0
  | b :: xs => edge a b + walk b xs

def lastBit (a : Bool) : Word → Bool
  | [] => a
  | b :: xs => lastBit b xs

def path (a : Bool) (xs : Word) (b : Bool) := walk a xs + edge (lastBit a xs) b

def wt : Word → ℕ
  | [] => 0
  | a :: xs => path a xs a

def diff : Word → Word → Word
  | a :: xs, b :: ys => (a != b) :: diff xs ys
  | _, _ => []

def dpair (x y : Word) := wt (diff x y)

def gain : Bool → Bool → Bool → Bool → ℕ
  | false, false, c, d => bit c + bit d
  | true, false, _, d => bit d
  | false, true, c, _ => bit c
  | true, true, _, _ => 1

def GoodOn (S : Word → Prop) (t T r : ℕ) (p : Word → Word) : Prop :=
  (∀ u, S u → (p u).length = r) ∧
  ∀ u v, S u → S v → wt u / T ≠ wt v / T →
    2*t+1 ≤ dpair (u ++ p u) (v ++ p v)

def Feasible (k t T r : ℕ) :=
  ∃ p, GoodOn (fun u => u.length = k) t T r p

theorem diff_append {x y : Word} (h : x.length = y.length) (p q : Word) :
    diff (x ++ p) (y ++ q) = diff x y ++ diff p q := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [diff]
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys => simp only [List.cons_append, diff, ih (Nat.succ.inj h)]

theorem diff_len {x y : Word} (h : x.length = y.length) :
    (diff x y).length = x.length := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [diff]
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys => simp only [diff, List.length_cons, ih (Nat.succ.inj h)]

theorem dist_append {x y : Word} (h : x.length = y.length) (p q : Word) :
    dpair (x ++ p) (y ++ q) = wt (diff x y ++ diff p q) := by
  rw [dpair, diff_append h]

@[simp] theorem path_nil (a b : Bool) : path a [] b = edge a b := by
  simp [path, walk, lastBit]

theorem path_cons (a c : Bool) (xs : Word) (b : Bool) :
    path a (c :: xs) b = edge a c + path c xs b := by
  simp [path, walk, lastBit, Nat.add_assoc]

theorem path_append (a : Bool) (xs ys : Word) (b : Bool) :
    path a (xs ++ ys) b = walk a xs + path (lastBit a xs) ys b := by
  induction xs generalizing a with
  | nil => simp [walk, lastBit]
  | cons c xs ih =>
    rw [List.cons_append, path_cons, ih, walk, lastBit, Nat.add_assoc]

theorem edge_gain (l r c d : Bool) :
    edge l c + edge d r = edge l r + gain l r c d := by
  cases l <;> cases r <;> cases c <;> cases d <;> decide

theorem exact_cyclic_boundary_gain (a c : Bool) (xs ys : Word) :
    wt ((a :: xs) ++ (c :: ys)) =
      wt (a :: xs) + walk c ys + gain (lastBit a xs) a c (lastBit c ys) := by
  rw [List.cons_append, wt, path_append, path_cons, wt]
  unfold path
  have := edge_gain (lastBit a xs) a c (lastBit c ys)
  omega

theorem worst_boundary_gain (a c : Bool) (xs ys : Word) :
    wt (a :: xs) + walk c ys + min (bit c) (bit (lastBit c ys)) ≤
      wt ((a :: xs) ++ (c :: ys)) := by
  rw [exact_cyclic_boundary_gain]
  apply Nat.add_le_add_left
  generalize lastBit a xs = l
  generalize lastBit c ys = d
  cases l <;> cases a <;> cases c <;> cases d <;> decide

theorem path_le (a : Bool) (xs : Word) (b : Bool) :
    path a xs b ≤ xs.length + 1 := by
  have h (i j : Bool) : edge i j ≤ 1 := by cases i <;> cases j <;> decide
  induction xs generalizing a with
  | nil => simpa using h a b
  | cons c xs ih =>
    rw [path_cons, List.length_cons]
    have := h a c
    specialize ih c
    omega

abbrev zeros (n : ℕ) := List.replicate n false

theorem path_zeros (a b : Bool) (n : ℕ) (xs : Word) :
    path a (zeros (n+1) ++ xs) b = bit a + path false xs b := by
  induction n generalizing a with
  | zero => cases a <;> simp [zeros, path_cons, bit, edge]
  | succ n ih =>
    rw [show zeros (n+1+1) = false :: zeros (n+1) by simp only [zeros, List.replicate_succ],
      List.cons_append, path_cons, ih]
    cases a <;> simp [bit, edge]

theorem path_ones (a b : Bool) (n : ℕ) (xs : Word) :
    path a (List.replicate (n+1) true ++ xs) b = n+1 + path true xs b := by
  induction n generalizing a with
  | zero => cases a <;> simp [path_cons, edge, bit]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, path_cons, ih]
    have : edge a true = 1 := by cases a <;> rfl
    omega

theorem bin_witness {T k : ℕ} (hT : 1 ≤ T) (hk : T+1 ≤ k) :
    ∃ xs : Word, xs.length + 1 = k ∧ 0 < xs.length ∧
      wt (false :: xs) / T ≠ wt (true :: xs) / T := by
  have h (a : Bool) (n : ℕ) :
      path a (zeros (n+1)) a = bit a + bit a := by
    simpa [edge] using path_zeros a a n []
  by_cases hsmall : T ≤ 2
  · let n := k-2
    refine ⟨zeros (n+1), ?_, ?_, ?_⟩
    · simp only [zeros, List.length_replicate]; unfold n; omega
    · simp [zeros]
    · rw [wt, wt, h, h, Nat.div_eq_of_lt (show bit false + bit false < T from hT)]
      exact Nat.ne_of_lt (Nat.div_pos hsmall hT)
  obtain ⟨m, hm⟩ : ∃ m, T = m+3 := ⟨T-3, by omega⟩
  let n := k-T
  refine ⟨List.replicate (m+1) true ++ zeros (n+1), ?_, ?_, ?_⟩
  · simp only [List.length_append, zeros, List.length_replicate]; unfold n; omega
  · simp [zeros]; omega
  · have h' (a : Bool) : path true (zeros (n+1)) a = 1 + bit a := by
      simpa [bit, edge] using path_zeros true a n []
    rw [wt, wt, path_ones, path_ones, h', h']
    simp only [bit]
    rw [Nat.div_eq_of_lt (by omega : m+1+(1+0) < T)]
    exact Nat.ne_of_lt (Nat.div_pos (by omega : T ≤ m+1+(1+1)) hT)

theorem diff_self (x : Word) : diff x x = zeros x.length := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp [diff, ih, zeros, List.replicate_succ]

theorem first_bit_lower_bound {k t T r : ℕ} (hT : 1 ≤ T) (hk : T+1 ≤ k)
    (h : Feasible k t T r) : 2*t-1 ≤ r := by
  obtain ⟨p, hp, hsep⟩ := h
  obtain ⟨xs, hlen, hpos, hbin⟩ := bin_witness hT hk
  have h0 : (false :: xs).length = k := hlen
  have h1 : (true :: xs).length = k := hlen
  have hs := hsep _ _ h0 h1 hbin
  let d := diff (p (false :: xs)) (p (true :: xs))
  have hd : d.length = r := (diff_len ((hp _ h0).trans (hp _ h1).symm)).trans (hp _ h0)
  rw [dist_append (h0.trans h1.symm), diff, diff_self, List.cons_append, wt] at hs
  change 2*t+1 ≤ path true (zeros xs.length ++ d) true at hs
  obtain ⟨n, hn⟩ : ∃ n, xs.length = n+1 := ⟨xs.length-1, by omega⟩
  rw [hn, path_zeros, bit] at hs
  have := path_le false d true
  omega

/- Insertion after a common zero, including arbitrary parity suffixes. -/

def pad (j n : ℕ) (x : Word) := x.take (j+1) ++ zeros n ++ x.drop (j+1)

def FixedZero (j : ℕ) (x : Word) : Prop :=
  ∃ l r : Word, l.length = j ∧ x = l ++ (false :: r)

theorem pad_spec (l r : Word) (n : ℕ) :
    pad l.length n (l ++ false :: r) = l ++ (false :: (zeros n ++ r)) := by
  induction l with
  | nil => simp [pad]
  | cons a l ih => simpa [pad] using ih

theorem pad_endpoints (a b : Bool) (l r : Word) (n : ℕ) :
    let u := (a :: l) ++ (false :: (r ++ [b]))
    let v := pad (a :: l).length n u
    v.head? = u.head? ∧ v.getLast? = u.getLast? := by
  dsimp only
  rw [pad_spec]
  constructor
  · rfl
  · simp only [← List.cons_append, ← List.append_assoc, List.getLast?_concat]

theorem pad_length (j n : ℕ) (x : Word) :
    (pad j n x).length = x.length + n := by
  simp only [pad, List.length_append, zeros, List.length_replicate,
    List.length_take, List.length_drop]
  omega

theorem zero_padding_isometry (l r : Word) (n : ℕ) :
    wt (l ++ (false :: (zeros n ++ r))) = wt (l ++ (false :: r)) := by
  have h : ∀ b : Bool, path false (zeros n ++ r) b = path false r b := by
    intro b
    cases n with
    | zero => rfl
    | succ n => simpa [bit] using path_zeros false b n r
  cases l with
  | nil => simp only [List.nil_append, wt, h]
  | cons a xs =>
    rw [List.cons_append, List.cons_append, wt, wt, path_append, path_append,
      path_cons, path_cons, h]

theorem pad_weight {j : ℕ} {x : Word} (hx : FixedZero j x) (n : ℕ) :
    wt (pad j n x) = wt x := by
  obtain ⟨l,r,rfl,rfl⟩ := hx
  rw [pad_spec, zero_padding_isometry]

theorem pad_code_distance {j : ℕ} {x y : Word}
    (hx : FixedZero j x) (hy : FixedZero j y) (n : ℕ) (p q : Word) :
    dpair (pad j n x ++ p) (pad j n y ++ q) = dpair (x ++ p) (y ++ q) := by
  obtain ⟨l,r,hl,rfl⟩ := hx
  obtain ⟨u,v,hu,rfl⟩ := hy
  have he := hl.trans hu.symm
  have hl' := pad_spec l r n
  have hu' := pad_spec u v n
  rw [hl] at hl'
  rw [hu] at hu'
  rw [hl', hu']
  simp only [dpair, List.append_assoc, List.cons_append, diff_append he, diff,
    diff_append (Eq.refl (zeros n).length), diff_self, zeros, List.length_replicate]
  exact zero_padding_isometry (diff l u) (diff (r ++ p) (v ++ q)) n

theorem append_zeros_ge (x : Word) (n : ℕ) : wt x ≤ wt (x ++ zeros n) := by
  cases n with
  | zero => simp [zeros]
  | succ n =>
    cases x with
    | nil => exact Nat.zero_le _
    | cons a xs =>
      rw [show zeros (n+1) = false :: zeros n by simp only [zeros, List.replicate_succ],
        exact_cyclic_boundary_gain]
      omega

theorem extend {S : Word → Prop} {t T r : ℕ} {p : Word → Word}
    (hS : ∀ u v, S u → S v → u.length = v.length)
    (h : GoodOn S t T r p) (n : ℕ) : GoodOn S t T (r+n) (fun u => p u ++ zeros n) := by
  constructor
  · intro u hu
    simp [h.1 u hu, zeros]
  · intro u v hu hv hb
    have hh := h.2 u v hu hv hb
    have he : (u ++ p u).length = (v ++ p v).length := by
      simp [h.1 u hu, h.1 v hv, hS u v hu hv]
    rw [← List.append_assoc, ← List.append_assoc, dist_append he, diff_self,
        show (zeros n).length = n by simp [zeros]]
    exact Nat.le_trans hh (append_zeros_ge _ _)

theorem transfer_obstruction {S : Word → Prop} {j m t T r k : ℕ}
    (hs : ∀ x, S x → x.length = m ∧ FixedZero j x)
    (bad : ¬ ∃ p, GoodOn S t T r p) (hk : m ≤ k)
    {s : ℕ} (h : Feasible k t T s) : r + 1 ≤ s := by
  by_cases hh : r + 1 ≤ s
  · exact hh
  obtain ⟨p,hp⟩ := h
  have ext := extend (fun _ _ hu hv => hu.trans hv.symm) hp (r-s)
  rw [show s + (r-s) = r by omega] at ext
  have hlen (u : Word) (hu : S u) : (pad j (k-m) u).length = k := by
    rw [pad_length, (hs u hu).1]; omega
  exfalso
  apply bad
  refine ⟨fun u => p (pad j (k-m) u) ++ zeros (r-s), fun u hu => ext.1 _ (hlen u hu), ?_⟩
  intro u v hu hv hb
  have hsep := ext.2 _ _ (hlen u hu) (hlen v hv)
  rw [pad_weight (hs u hu).2, pad_weight (hs v hv).2,
    pad_code_distance (hs u hu).2 (hs v hv).2] at hsep
  exact hsep hb

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Operational minimum, gap inequalities and the eventual plateau. -/
namespace InfoTheory.PaperProofs.SymbolPairFCC
open scoped Classical

theorem diff_comm (x y : Word) : diff x y = diff y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => rfl
    | cons b ys => rw [diff, diff, ih]; cases a <;> cases b <;> rfl

theorem dpair_comm (x y : Word) : dpair x y = dpair y x := by
  rw [dpair, dpair, diff_comm]
theorem path_triangle {x y : Word} (h : x.length = y.length) (a b c d : Bool) :
    path b y d ≤ path a x c + path (a != b) (diff x y) (c != d) := by
  have he (i j k l : Bool) : edge j l ≤ edge i k + edge (i != j) (k != l) := by
    cases i <;> cases j <;> cases k <;> cases l <;> decide
  induction x generalizing y a b with
  | nil =>
    cases y with
    | nil => simpa [diff] using he a b c d
    | cons => simp at h
  | cons i xs ih =>
    cases y with
    | nil => simp at h
    | cons j ys =>
      simp only [diff, path_cons]
      have := he a b i j
      specialize ih (Nat.succ.inj h) i j
      omega

theorem wt_le_add {x y : Word} (h : x.length = y.length) :
    wt y ≤ wt x + dpair x y := by
  cases x with
  | nil => cases y <;> simp_all [wt, dpair, diff]
  | cons a xs =>
    cases y with
    | nil => simp at h
    | cons b ys => exact path_triangle (Nat.succ.inj h) a b a b

def ones : Word → ℕ
  | [] => 0
  | a :: xs => bit a + ones xs

theorem path_rigidity (a b : Bool) (xs : Word) :
    bit a + ones xs ≤ path a xs b ∧ (bit a + ones xs = path a xs b →
      bit b ≤ bit a ∧ (a = false → ones xs = 0) ∧ (b = true → ones xs = xs.length)) := by
  induction xs generalizing a with
  | nil => cases a <;> cases b <;> decide
  | cons c xs ih =>
    specialize ih c
    rw [path_cons, ones, List.length_cons]
    have he : bit a ≤ edge a c ∧ (bit a = edge a c → bit c ≤ bit a) := by
      cases a <;> cases c <;> decide
    refine ⟨by omega, fun eq => ?_⟩
    obtain ⟨le,hf,ht⟩ := ih.2 (by omega)
    have := he.2 (by omega)
    refine ⟨by omega, ?_, ?_⟩
    · rintro rfl
      cases c <;> simp_all [bit]
    · rintro rfl
      cases c <;> simp [bit] at le ht ⊢; omega

theorem ones_diff {x y : Word} (h : x.length = y.length) :
    (ones (diff x y) = 0 ↔ x = y) ∧
    ones (diff x y) % 2 = (ones x + ones y) % 2 := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [diff, ones]
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      specialize ih (Nat.succ.inj h)
      cases a <;> cases b <;> simp [diff, ones, bit, ih.1] <;> omega

theorem ones_append (x y : Word) : ones (x ++ y) = ones x + ones y := by
  induction x <;> simp_all [ones, Nat.add_assoc]

theorem wt_rigidity (x : Word) :
    ones x ≤ wt x ∧ (ones x = wt x → ones x = 0 ∨ ones x = x.length) := by
  cases x with
  | nil => simp [ones, wt]
  | cons a xs =>
    have h := path_rigidity a a xs
    rw [ones, wt]
    refine ⟨h.1, fun eq => ?_⟩
    obtain ⟨_,hf,ht⟩ := h.2 eq
    cases a
    · exact Or.inl (by simp [bit, hf])
    · exact Or.inr (by simp [bit, ht, Nat.add_comm])

theorem dpair_two {x y : Word} (h : x.length = y.length) (hk : 2 ≤ x.length)
    (hne : x ≠ y) : 2 ≤ dpair x y := by
  have h0 := mt (ones_diff h).1.mp hne
  have := wt_rigidity (diff x y)
  rw [diff_len h] at this
  unfold dpair
  omega

def copies (x : Word) : ℕ → Word
  | 0 => []
  | n+1 => x ++ copies x n

theorem copies_len (x : Word) (n : ℕ) : (copies x n).length = x.length * n := by
  induction n <;> simp_all [copies, Nat.mul_succ, Nat.add_comm]

theorem copies_ones {x y : Word} (h : x.length = y.length) (hne : x ≠ y) (n : ℕ) :
    n ≤ ones (diff (copies x n) (copies y n)) := by
  have h0 := mt (ones_diff h).1.mp hne
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [copies, copies, diff_append h, ones_append]; omega

theorem feasible_exists (k t T : ℕ) : ∃ r, Feasible k t T r := by
  refine ⟨k*(2*t), fun x => copies x (2*t), fun x hx => ?_, ?_⟩
  · rw [copies_len, hx]
  intro x y hx hy hb
  have h := hx.trans hy.symm
  have hn : x ≠ y := fun he => hb (congrArg (fun z => wt z / T) he)
  rw [dist_append h]
  apply Nat.le_trans _ (wt_rigidity _).1
  rw [ones_append]
  dsimp only
  have := copies_ones h hn (2*t)
  have := mt (ones_diff h).1.mp hn
  omega

noncomputable def redundancy (k t T : ℕ) := Nat.find (feasible_exists k t T)
theorem feasible_min (k t T : ℕ) : Feasible k t T (redundancy k t T) := by
  exact Nat.find_spec (feasible_exists k t T)
theorem minimum_le {k t T r : ℕ} (h : Feasible k t T r) : redundancy k t T ≤ r := by
  exact Nat.find_min' (feasible_exists k t T) h

theorem first_bit_min {k T : ℕ} (t : ℕ) (hT : 1 ≤ T) (hk : T+1 ≤ k) :
    2*t-1 ≤ redundancy k t T := by
  exact first_bit_lower_bound hT hk (feasible_min k t T)

theorem obstruction_min {S : Word → Prop} {j m t T r k : ℕ}
    (hs : ∀ x, S x → x.length = m ∧ FixedZero j x)
    (bad : ¬ ∃ p, GoodOn S t T r p) (hk : m ≤ k) :
    r + 1 ≤ redundancy k t T := by
  exact transfer_obstruction hs bad hk (feasible_min k t T)

theorem one_error {k T : ℕ} (hT : 1 ≤ T) (hk : T+1 ≤ k) :
    redundancy k 1 T = 1 := by
  apply Nat.le_antisymm _ (first_bit_min 1 hT hk)
  apply minimum_le
  let p := fun x => decide (ones x % 2 = 1)
  refine ⟨fun x => [p x], fun _ _ => rfl, ?_⟩
  intro x y hx hy hb
  have h := hx.trans hy.symm
  have hn : x ≠ y := fun he => hb (congrArg (fun z => wt z / T) he)
  have h0 := mt (ones_diff h).1.mp hn
  have hpar := (ones_diff h).2
  rw [dist_append h]
  change 3 ≤ wt (diff x y ++ [(p x != p y)])
  have ht := wt_rigidity (diff x y ++ [(p x != p y)])
  rw [ones_append, List.length_append, diff_len h, List.length_cons, List.length_nil,
      ones, ones] at ht
  have hp : bit (p x != p y) = ones (diff x y) % 2 := by
    by_cases h1 : ones x % 2 = 1 <;> by_cases h2 : ones y % 2 = 1 <;>
      simp [p, h1, h2, bit] <;> omega
  rw [hp] at ht
  omega

def Plateau (t T : ℕ) := 1 ≤ T ∧ ∃ K, ∀ k ≥ K, redundancy k t T = 2*t-1

theorem append_mono (x y : Word) : wt x ≤ wt (x ++ y) := by
  cases x with
  | nil => exact Nat.zero_le _
  | cons a xs =>
    cases y with
    | nil => simp
    | cons c ys => rw [exact_cyclic_boundary_gain]; omega

theorem bin_gap {x y : Word} {T d : ℕ} (h : x.length = y.length)
    (hT : 1 ≤ T) (hd : wt x / T + d + 1 ≤ wt y / T) :
    d*T + 1 ≤ dpair x y := by
  have h1 := Nat.mul_le_mul_right T hd
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h1
  have h2 := Nat.mod_add_div (wt x) T
  have h3 := Nat.mod_add_div (wt y) T
  rw [Nat.mul_comm T] at h2 h3
  have := Nat.mod_lt (wt x) hT
  have := wt_le_add h
  omega

theorem ordered_feasible {k t T r : ℕ} (p : Word → Word) (hp : ∀ x, (p x).length = r)
    (hs : ∀ x y : Word, x.length = k → y.length = k → wt x / T < wt y / T →
      2*t+1 ≤ dpair (x ++ p x) (y ++ p y)) : Feasible k t T r := by
  refine ⟨p, fun x _ => hp x, ?_⟩
  intro x y hx hy hd
  by_cases h : wt x / T < wt y / T
  · exact hs x y hx hy h
  rw [dpair_comm]
  exact hs y x hy hx (by omega)

theorem diff_rep (a b : Bool) (n : ℕ) :
    diff (List.replicate n a) (List.replicate n b) = List.replicate n (a != b) := by
  induction n <;> simp_all [List.replicate_succ, diff]

theorem append_true (x : Word) (hx : 0 < x.length) (n : ℕ) :
    wt x + n ≤ wt (x ++ List.replicate n true) := by
  cases x with
  | nil => simp at hx
  | cons a xs =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.cons_append, wt, wt, path_append]
      have hr := path_ones (lastBit a xs) a n []
      simp [edge, bit] at hr
      rw [hr]
      unfold path
      have : edge (lastBit a xs) a ≤ 1 := by
        generalize lastBit a xs = b
        cases b <;> cases a <;> decide
      omega

theorem wide_bins {k t T : ℕ} (ht : 1 ≤ t) (hT : 2*t ≤ T) (hk : T+1 ≤ k) :
    redundancy k t T = 2*t-1 := by
  have hpos : 1 ≤ T := by omega
  apply Nat.le_antisymm _ (first_bit_min t hpos hk)
  apply minimum_le
  let c := fun x => decide (wt x / T % 2 = 1)
  apply ordered_feasible (fun x => List.replicate (2*t-1) (c x)) (by simp)
  intro x y hx hy hb
  have h := hx.trans hy.symm
  rw [dist_append h, diff_rep]
  by_cases hc : c x = c y
  · have hd : wt x / T + 1 + 1 ≤ wt y / T := by
      simp [c] at hc
      omega
    have := bin_gap h hpos hd
    apply Nat.le_trans _ (append_mono _ _)
    change 2*t+1 ≤ dpair x y
    omega
  rw [show (c x != c y) = true by simp [hc]]
  apply Nat.le_trans _ (append_true _ (by rw [diff_len h]; omega) _)
  have hn : x ≠ y := by intro he; rw [he] at hb; omega
  have := dpair_two h (by omega) hn
  unfold dpair at this
  omega

theorem plateau_exists (t : ℕ) : ∃ T, Plateau t T := by
  by_cases ht : 1 ≤ t
  · exact ⟨2*t, by omega, 2*t+1, fun _ hk => wide_bins ht (Nat.le_refl _) hk⟩
  have h0 : t = 0 := by omega
  subst t
  refine ⟨1, by decide, 2, fun k hk => Nat.le_antisymm (minimum_le ?_) (Nat.zero_le _)⟩
  apply ordered_feasible (fun _ => []) (fun _ => rfl)
  intro x y hx hy hb
  simp only [List.append_nil]
  have hn : x ≠ y := by intro he; rw [he] at hb; omega
  have := dpair_two (hx.trans hy.symm) (by omega) hn
  omega
noncomputable def threshold (t : ℕ) := Nat.find (plateau_exists t)
theorem threshold_spec (t : ℕ) : Plateau t (threshold t) := by
  exact Nat.find_spec (plateau_exists t)
theorem threshold_le {t T : ℕ} (h : Plateau t T) : threshold t ≤ T := by
  exact Nat.find_min' (plateau_exists t) h
theorem threshold_one : threshold 1 = 1 := by
  apply Nat.le_antisymm _ (threshold_spec 1).1
  exact threshold_le ⟨by decide, 2, fun _ hk => one_error (by decide) hk⟩

end InfoTheory.PaperProofs.SymbolPairFCC
end
