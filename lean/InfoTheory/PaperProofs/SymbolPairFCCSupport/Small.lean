module
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Periodic

@[expose] public section

section
/-! The six-vertex lower bounds, with the two crossing pairs counted separately. -/
namespace InfoTheory.PaperProofs.SymbolPairFCC

abbrev V := Fin 6
abbrev Column := V → Bool
abbrev Rows := V → Word

def total (f : V → V → ℕ) :=
  f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 0 5 +
  f 1 2 + f 1 3 + f 1 4 + f 1 5 + f 2 3 + f 2 4 + f 2 5 +
  f 3 4 + f 3 5 + f 4 5

theorem total_add (f g : V → V → ℕ) :
    total (fun i j => f i j + g i j) = total f + total g := by
  simp only [total]; omega

theorem total_mono {f g : V → V → ℕ} (h : ∀ i j, i < j → f i j ≤ g i j) :
    total f ≤ total g := by
  unfold total
  have := h 0 1 (by decide)
  have := h 0 2 (by decide)
  have := h 0 3 (by decide)
  have := h 0 4 (by decide)
  have := h 0 5 (by decide)
  have := h 1 2 (by decide)
  have := h 1 3 (by decide)
  have := h 1 4 (by decide)
  have := h 1 5 (by decide)
  have := h 2 3 (by decide)
  have := h 2 4 (by decide)
  have := h 2 5 (by decide)
  have := h 3 4 (by decide)
  have := h 3 5 (by decide)
  have := h 4 5 (by decide)
  omega

def columnCost (a b : Column) := total fun i j => edge (a i != a j) (b i != b j)
def Cap (a : Column) (L : ℕ) := ∀ b, columnCost a b ≤ L

set_option maxHeartbeats 1200000 in
theorem universal_cap (a : Column) : Cap a 13 := by
  have h : ∀ (a0 a1 a2 a3 a4 a5 : Bool) (b0 b1 b2 b3 b4 b5 : Bool),
      edge (a0 != a1) (b0 != b1) +
      edge (a0 != a2) (b0 != b2) +
      edge (a0 != a3) (b0 != b3) +
      edge (a0 != a4) (b0 != b4) +
      edge (a0 != a5) (b0 != b5) +
      edge (a1 != a2) (b1 != b2) +
      edge (a1 != a3) (b1 != b3) +
      edge (a1 != a4) (b1 != b4) +
      edge (a1 != a5) (b1 != b5) +
      edge (a2 != a3) (b2 != b3) +
      edge (a2 != a4) (b2 != b4) +
      edge (a2 != a5) (b2 != b5) +
      edge (a3 != a4) (b3 != b4) +
      edge (a3 != a5) (b3 != b5) +
      edge (a4 != a5) (b4 != b5) ≤ 13 := by decide +kernel
  intro b
  exact h (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
theorem zero_cap : Cap (fun _ => false) 9 := by
  have h : ∀  (b0 b1 b2 b3 b4 b5 : Bool),
      edge (false != false) (b0 != b1) +
      edge (false != false) (b0 != b2) +
      edge (false != false) (b0 != b3) +
      edge (false != false) (b0 != b4) +
      edge (false != false) (b0 != b5) +
      edge (false != false) (b1 != b2) +
      edge (false != false) (b1 != b3) +
      edge (false != false) (b1 != b4) +
      edge (false != false) (b1 != b5) +
      edge (false != false) (b2 != b3) +
      edge (false != false) (b2 != b4) +
      edge (false != false) (b2 != b5) +
      edge (false != false) (b3 != b4) +
      edge (false != false) (b3 != b5) +
      edge (false != false) (b4 != b5) ≤ 9 := by decide +kernel
  intro b
  exact h  (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
theorem singleton_cap (i : V) : Cap (fun j => decide (i = j)) 11 := by
  have h : ∀ (i : V) (b0 b1 b2 b3 b4 b5 : Bool),
      edge (decide (i = (0 : V)) != decide (i = (1 : V))) (b0 != b1) +
      edge (decide (i = (0 : V)) != decide (i = (2 : V))) (b0 != b2) +
      edge (decide (i = (0 : V)) != decide (i = (3 : V))) (b0 != b3) +
      edge (decide (i = (0 : V)) != decide (i = (4 : V))) (b0 != b4) +
      edge (decide (i = (0 : V)) != decide (i = (5 : V))) (b0 != b5) +
      edge (decide (i = (1 : V)) != decide (i = (2 : V))) (b1 != b2) +
      edge (decide (i = (1 : V)) != decide (i = (3 : V))) (b1 != b3) +
      edge (decide (i = (1 : V)) != decide (i = (4 : V))) (b1 != b4) +
      edge (decide (i = (1 : V)) != decide (i = (5 : V))) (b1 != b5) +
      edge (decide (i = (2 : V)) != decide (i = (3 : V))) (b2 != b3) +
      edge (decide (i = (2 : V)) != decide (i = (4 : V))) (b2 != b4) +
      edge (decide (i = (2 : V)) != decide (i = (5 : V))) (b2 != b5) +
      edge (decide (i = (3 : V)) != decide (i = (4 : V))) (b3 != b4) +
      edge (decide (i = (3 : V)) != decide (i = (5 : V))) (b3 != b5) +
      edge (decide (i = (4 : V)) != decide (i = (5 : V))) (b4 != b5) ≤ 11 := by decide +kernel
  intro b
  exact h i (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)

def segmentCost (a : Column) (p : Rows) (b : Column) :=
  total fun i j => path (a i != a j) (diff (p i) (p j)) (b i != b j)

theorem segment_bound {a b : Column} {L R n : ℕ} {p : Rows}
    (hp : ∀ i, (p i).length = n+1) (hl : Cap a L) (hr : Cap b R) :
    segmentCost a p b ≤ L + 13*n + R := by
  induction n generalizing a p L
  all_goals
    let c : Column := fun i => (p i).headD false
    let q : Rows := fun i => (p i).tail
    have he (i : V) : p i = c i :: q i := by
      specialize hp i
      unfold c q
      cases h : p i with
      | nil => rw [h] at hp; simp at hp
      | cons => rfl
    have hs : segmentCost a p b = columnCost a c + segmentCost c q b := by
      unfold segmentCost columnCost
      rw [← total_add]
      congr 1
      funext i j
      rw [he i, he j, diff, path_cons]
    rw [hs]
    have hL := hl c
  case zero =>
      have path_nil_or_empty (a b : Bool) : path a (diff [] []) b = edge a b := path_nil a b
      have hq0 (i : V) : q i = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp [q, hp]
      have hh : segmentCost c q b = columnCost b c := by
        unfold segmentCost columnCost
        congr 1
        funext i j
        rw [hq0 i, hq0 j, path_nil_or_empty, edge_symm]
      rw [hh]
      have := hr c
      omega
  case succ n ih =>
      have hqn (i : V) : (q i).length = n+1 := by simp [q, hp]
      have := ih hqn (universal_cap c)
      omega

def first : Word → Bool
  | [] => false
  | a :: _ => a

def finalBit : Word → Bool
  | [] => false
  | a :: xs => lastBit a xs

theorem joins {x y : Word} (hx : 0 < x.length) (he : x.length = y.length) (p q : Word) :
    dpair (x ++ p) (y ++ q) + edge (finalBit x != finalBit y) (first x != first y) =
      dpair x y + path (finalBit x != finalBit y) (diff p q) (first x != first y) := by
  have hlast (a b : Bool) (u v : Word) (h : u.length = v.length) :
      lastBit (a != b) (diff u v) = (lastBit a u != lastBit b v) := by
    induction u generalizing a b v with
    | nil => cases v <;> simp_all [lastBit, diff]
    | cons c u ih =>
      cases v with
      | nil => simp at h
      | cons d v => exact ih c d v (Nat.succ.inj h)
  cases x with
  | nil => simp at hx
  | cons a xs =>
    cases y with
    | nil => simp at he
    | cons b ys =>
      rw [dist_append he, dpair, diff, List.cons_append, wt, wt, path_append,
          hlast _ _ _ _ (Nat.succ.inj he), first, first, finalBit, finalBit]
      unfold path
      rw [hlast _ _ _ _ (Nat.succ.inj he)]
      omega

theorem six_bound {k t T L R : ℕ} (ht : 1 ≤ t) (hT : 1 ≤ T) (hk : T+1 ≤ k)
    (x : Rows) (hx : ∀ i, (x i).length = k)
    (hb : ∀ i j, i < j → wt (x i) / T ≠ wt (x j) / T)
    (hl : Cap (finalBit ∘ x) L) (hr : Cap (first ∘ x) R) :
    30*t + 28 + columnCost (finalBit ∘ x) (first ∘ x) ≤
      total (fun i j => dpair (x i) (x j)) + L + R + 13 * redundancy k t T := by
  obtain ⟨p, hlen, hsep⟩ := feasible_min k t T
  obtain ⟨n,hn⟩ : ∃ n, redundancy k t T = n+1 := by
    have := first_bit_min t hT hk
    exact ⟨redundancy k t T - 1, by omega⟩
  let F := finalBit ∘ x
  let B := first ∘ x
  have hsg := segment_bound (p := p ∘ x) (fun i => (hlen _ (hx i)).trans hn) hl hr
  have hsum : total (fun _ _ => 2*t+1) + columnCost F B ≤
      total (fun i j => dpair (x i) (x j)) + segmentCost F (p ∘ x) B := by
    unfold columnCost segmentCost
    rw [← total_add, ← total_add]
    apply total_mono
    intro i j hij
    dsimp only [F, B, Function.comp_apply]
    rw [← joins (by rw [hx]; omega) ((hx i).trans (hx j).symm)]
    exact Nat.add_le_add_right (hsep _ _ (hx i) (hx j) (hb i j hij)) _
  have hnum : total (fun _ _ => 2*t+1) = 30*t+15 := by simp only [total]; omega
  rw [hnum] at hsum
  unfold F B at hsum
  omega

def smallRows : Rows := table
  ["000010000", "000110000", "010010000", "010110000", "110110000", "010110001"] ∘ Fin.val

theorem small_fixed (i : V) : FixedZero 2 (smallRows i) := by
  have h : ∀ j : V, ((smallRows j).take 2).length = 2 ∧
      smallRows j = (smallRows j).take 2 ++ false :: (smallRows j).drop 3 := by decide +kernel
  exact ⟨_, _, h i⟩

theorem pad_final (x : Word) (hx : FixedZero 2 x) (n : ℕ) :
    first (pad 2 n x) = first x ∧ finalBit (pad 2 n x) = finalBit x := by
  obtain ⟨l,r,h,rfl⟩ := hx
  have he := pad_spec l r n
  rw [h] at he
  rw [he]
  match l with
  | [] => simp at h
  | [a] => simp at h
  | a::b::l =>
    clear he
    have ht : lastBit false (zeros n ++ r) = lastBit false r := by
      induction n with
      | zero => rfl
      | succ n ih => exact ih
    rw [show l = [] by simpa using h]
    exact ⟨rfl, ht⟩

theorem six_T1 {k t : ℕ} (ht : 1 ≤ t) (hk : 9 ≤ k) :
    30*t ≤ 13 * redundancy k t 1 + 34 := by
  let x : Rows := pad 2 (k-9) ∘ smallRows
  have hx (i : V) : (x i).length = k := by
    have hi : ∀ j : V, (smallRows j).length = 9 := by decide +kernel
    unfold x
    rw [Function.comp_apply, pad_length, hi]
    omega
  have hb (i j : V) (hij : i < j) : wt (x i) / 1 ≠ wt (x j) / 1 := by
    have h : ∀ u v : V, u < v → wt (smallRows u) ≠ wt (smallRows v) := by decide +kernel
    simp only [x, Function.comp_apply, Nat.div_one, pad_weight (small_fixed _)]
    exact h i j hij
  have hf : finalBit ∘ x = (fun j => decide ((5 : V) = j)) := by
    have h : ∀ j : V, finalBit (smallRows j) = decide ((5 : V) = j) := by decide +kernel
    funext j
    exact (pad_final _ (small_fixed j) _).2.trans (h j)
  have hg : first ∘ x = (fun j => decide ((4 : V) = j)) := by
    have h : ∀ j : V, first (smallRows j) = decide ((4 : V) = j) := by decide +kernel
    funext j
    exact (pad_final _ (small_fixed j) _).1.trans (h j)
  have hc : columnCost (finalBit ∘ x) (first ∘ x) = 9 := by rw [hf,hg]; decide +kernel
  have hd : total (fun i j => dpair (x i) (x j)) = 49 := by
    have h : (fun i j => dpair (x i) (x j)) =
        (fun i j => dpair (smallRows i) (smallRows j)) := by
      funext i j
      simpa [x] using pad_code_distance (small_fixed i) (small_fixed j) (k-9) [] []
    rw [h]
    decide +kernel
  have hh := six_bound (L := 11) (R := 11) ht (T := 1) (by decide) (by omega) x hx hb
    (by rw [hf]; exact singleton_cap _) (by rw [hg]; exact singleton_cap _)
  rw [hc,hd] at hh
  omega

def run (m : ℕ) (a : Bool) (xs : Word) :=
  List.replicate (m+1) a ++ false :: xs

def chain (m n : ℕ) (a b c d e f : Bool) : Word :=
  false :: run m a (run m b (zeros (n+1) ++ run (3*m+3) c
    (run m d (List.replicate (m+1) e ++ [f]))))

theorem path_run (m : ℕ) (a : Bool) (x : Word) :
    path false (run m a x) false = (m+2)*bit a + path false x false := by
  cases a
  · rw [run, path_zeros, path_cons]
    simp [bit, edge]
  · rw [run, path_ones, path_cons]
    simp only [edge, bit, Bool.true_or, Nat.mul_one]
    omega

theorem chain_weight (m n : ℕ) (a b c d e f : Bool) :
    wt (chain m n a b c d e f) =
      (m+2)*bit a + ((m+2)*bit b + ((3*m+5)*bit c + ((m+2)*bit d +
        ((m+1)*bit e + (edge e f + bit f))))) := by
  rw [chain, wt, path_run, path_run, path_zeros, path_run, path_run]
  cases e
  · rw [path_zeros, path_cons, path_nil]
    cases f <;> simp [bit, edge]
  · rw [path_ones, path_cons, path_nil]
    cases f <;> simp [bit, edge]

theorem run_diff (m : ℕ) (a b : Bool) (x y : Word) :
    diff (run m a x) (run m b y) = run m (a != b) (diff x y) := by
  unfold run
  rw [diff_append (by simp), diff_rep, diff]
  rfl

theorem chain_diff (m n : ℕ) (a b c d e f i j k l u v : Bool) :
    diff (chain m n a b c d e f) (chain m n i j k l u v) =
      chain m n (a != i) (b != j) (c != k) (d != l) (e != u) (f != v) := by
  rw [chain, chain, diff, run_diff, run_diff, diff_append (Eq.refl _),
    diff_self, run_diff, run_diff, diff_append (by simp), diff_rep]
  simp [diff, zeros, chain]

theorem run_last (m : ℕ) (a b : Bool) (x : Word) :
    lastBit a (List.replicate (m+1) b ++ x) = lastBit b x := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => exact ih b

theorem chain_last (m n : ℕ) (a b c d e f : Bool) :
    finalBit (chain m n a b c d e f) = f := by
  simp only [chain, finalBit, run, zeros, run_last, lastBit]

def shifted (m n : ℕ) (i : V) :=
  chain m n (decide (4 ≤ i.val)) (decide (5 ≤ i.val)) true
    (decide (1 ≤ i.val)) (decide (2 ≤ i.val)) (decide (3 ≤ i.val))

@[simp] private theorem v1 : (1 : V).val = 1 := rfl

@[simp] private theorem v2 : (2 : V).val = 2 := rfl

@[simp] private theorem v3 : (3 : V).val = 3 := rfl

@[simp] private theorem v4 : (4 : V).val = 4 := rfl

@[simp] private theorem v5 : (5 : V).val = 5 := rfl

theorem shifted_bin (m n : ℕ) (i : V) : wt (shifted m n i) / (m+2) = i.val+2 := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by revert i; decide +kernel
  apply Nat.div_eq_of_lt_le <;> rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp +decide [shifted, chain_weight, edge, bit] <;> omega

theorem shifted_sum (m n : ℕ) :
    total (fun i j => dpair (shifted m n i) (shifted m n j)) = 26*(m+2)+12 := by
  simp +decide [total, dpair, shifted, chain_diff, chain_weight, edge, bit]
  omega

theorem six_Tge2 {k t T : ℕ} (ht : 1 ≤ t) (hT : 2 ≤ T) (hk : 7*T+1 ≤ k) :
    30*t + 3 ≤ 13 * redundancy k t T + 26*T := by
  obtain ⟨m,rfl⟩ : ∃ m, T=m+2 := ⟨T-2, by omega⟩
  let n := k-(7*(m+2)+1)
  let x : Rows := shifted m n
  have hx (i : V) : (x i).length = k := by
    simp only [x, shifted, chain, run, zeros, List.length_cons, List.length_append,
      List.length_replicate, List.length_nil]
    unfold n
    omega
  have hb (i j : V) (hij : i < j) : wt (x i) / (m+2) ≠ wt (x j) / (m+2) := by
    unfold x
    rw [shifted_bin, shifted_bin]
    exact Nat.ne_of_lt (Nat.add_lt_add_right hij 2)
  have hf : finalBit ∘ x = (fun i : V => decide (3 ≤ i.val)) := by
    funext i
    exact chain_last _ _ _ _ _ _ _ _
  have hg : first ∘ x = (fun _ => false) := rfl
  have hc : columnCost (finalBit ∘ x) (first ∘ x) = 9 := by rw [hf,hg]; decide +kernel
  have hh := six_bound (L := 13) (R := 9) ht (T := m+2) (by omega) (by omega)
    x hx hb (universal_cap _) (by rw [hg]; exact zero_cap)
  rw [hc] at hh
  unfold x at hh
  rw [shifted_sum] at hh
  omega

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Small parameters. Five finite nonexistence tests are supplied by Refutation. Universal lengths and widths are quantified here. -/
namespace InfoTheory.PaperProofs.SymbolPairFCC

def Missing (m j t : ℕ) :=
  ¬ ∃ p, GoodOn (fun x => x.length = m ∧ FixedZero j x) t 1 (2*t-1) p

structure Obstructions : Prop where
  five : ¬ Feasible 5 2 1 3
  six : Missing 6 3 2
  seven : Missing 7 3 3
  eight : Missing 8 4 4
  eight' : Missing 8 3 5

def tinyCode : Word → Word
  | [a,b,c,d] => table
      ["000", "011", "110", "101", "111", "100", "001", "010",
       "101", "110", "011", "000", "010", "001", "100", "000"]
      (8*bit a + 4*bit b + 2*bit c + bit d)
  | _ => []

theorem decompose_four (x : Word) (h : x.length = 4) : ∃ a b c d, x = [a,b,c,d] := by
  match x with
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at h
  | [a,b,c,d] => exact ⟨_,_,_,_,rfl⟩

theorem four_bits : redundancy 4 2 1 = 3 := by
  apply Nat.le_antisymm _ (first_bit_min 2 (by decide) (by decide))
  apply minimum_le
  refine ⟨tinyCode, ?_, ?_⟩
  · intro x hx
    obtain ⟨a,b,c,d,rfl⟩ := decompose_four x hx
    have h : ∀ a b c d, (tinyCode [a,b,c,d]).length = 3 := by decide +kernel
    exact h a b c d
  intro x y hx hy
  obtain ⟨a,b,c,d,rfl⟩ := decompose_four x hx
  obtain ⟨e,f,g,h,rfl⟩ := decompose_four y hy
  have h' : ∀ a b c d e f g h : Bool,
      let u := [a,b,c,d]
      let v := [e,f,g,h]
      wt u / 1 ≠ wt v / 1 → 5 ≤ dpair (u ++ tinyCode u) (v ++ tinyCode v) := by
    decide +kernel
  exact h' a b c d e f g h

theorem missing_min {m j t k : ℕ} (h : Missing m j t) (hk : m ≤ k) :
    2*t ≤ redundancy k t 1 := by
  have h' := obstruction_min (S := fun x => x.length = m ∧ FixedZero j x)
    (fun _ hx => hx) h hk
  omega

theorem small_weight (H : Obstructions) {k : ℕ} :
    (5 ≤ k → redundancy k 2 1 = 4) ∧ (7 ≤ k → redundancy k 3 1 = 6) ∧
    (8 ≤ k → redundancy k 4 1 = 8) ∧
    (8 ≤ k → 10 ≤ redundancy k 5 1 ∧ redundancy k 5 1 ≤ 11) ∧
    (9 ≤ k → 12 ≤ redundancy k 6 1) := by
  refine ⟨fun hk => Nat.le_antisymm (book_2_1 (by omega) (by decide)) ?_,
    fun hk => Nat.le_antisymm (book_3_1 (by omega) (by decide)) (missing_min H.seven hk),
    fun hk => Nat.le_antisymm (book_4_1 (by omega) (by decide)) (missing_min H.eight hk),
    fun hk => ⟨missing_min H.eight' hk, book_5_1 (by omega) (by decide)⟩, ?_⟩
  · by_cases he : k=5
    · subst k
      have h := first_bit_min 2 (T := 1) (k := 5) (by decide) (by decide)
      by_cases h3 : redundancy 5 2 1 = 3
      · exact False.elim (H.five (h3 ▸ feasible_min 5 2 1))
      omega
    exact missing_min H.six (by omega)
  · intro hk
    have := six_T1 (t := 6) (by decide) hk
    omega

theorem small_bins {k t T : ℕ} (hk : T+1 ≤ k)
    (hp : 2 ≤ t ∧ t ≤ 6 ∧ 2 ≤ T ∨ 7 ≤ t ∧ t ≤ 10 ∧ 3 ≤ T) :
    redundancy k t T = 2*t-1 := by
  apply Nat.le_antisymm _ (first_bit_min t (by omega) hk)
  have hk2 : 2 ≤ k := by omega
  rcases hp with ⟨ht,h6,hT⟩|⟨ht,h10,hT⟩
  · by_cases h3 : t ≤ 3
    · exact four_words ht hT (by omega) hk2
    rcases show t=4 ∨ t=5 ∨ t=6 by omega with rfl|rfl|rfl
    · exact eight_words (by decide) (by omega) hk2
    · exact book_5_2 hk2 hT
    · exact book_6_2 hk2 hT
  rcases show t=7 ∨ t=8 ∨ t=9 ∨ t=10 by omega with rfl|rfl|rfl|rfl
  · exact book_7_3 hk2 hT
  · exact book_8_3 hk2 hT
  · exact book_9_3 hk2 hT
  · exact book_10_3 hk2 hT

theorem weight_obstruction (H : Obstructions) {t k : ℕ} (ht : 2 ≤ t) (hk : 9 ≤ k) :
    2*t ≤ redundancy k t 1 := by
  have h := six_T1 (t := t) (by omega) hk
  obtain ⟨h2,h3,h4,h5,_⟩ := small_weight H (k := k)
  have hl := (h5 (by omega)).1
  rcases show t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ 6 ≤ t by omega with rfl|rfl|rfl|rfl|h6 <;> omega

theorem threshold_two_le (H : Obstructions) {t : ℕ} (ht : 2 ≤ t) :
    2 ≤ threshold t := by
  obtain ⟨hp,K,h⟩ := threshold_spec t
  by_cases he : threshold t=1
  · rw [he] at h
    specialize h (K+9) (by omega)
    have := weight_obstruction H ht (k := K+9) (by omega)
    omega
  omega

theorem corridor_lower (H : Obstructions) {t : ℕ} (ht : 2 ≤ t) :
    (2*t+20)/13 ≤ threshold t := by
  obtain ⟨_,K,h⟩ := threshold_spec t
  have h2 := threshold_two_le H ht
  specialize h (K+7*threshold t+1) (by omega)
  have := six_Tge2 (t := t) (k := K+7*threshold t+1) (by omega) h2 (by omega)
  omega

theorem small_thresholds (H : Obstructions) :
    threshold 1 = 1 ∧
    (∀ t, 2 ≤ t → t ≤ 6 → threshold t = 2) ∧
    (∀ t, 7 ≤ t → t ≤ 9 → threshold t = 2 ∨ threshold t = 3) ∧
    threshold 10 = 3 := by
  have h3 (t : ℕ) (ht : 7 ≤ t) (h10 : t ≤ 10) : threshold t ≤ 3 := by
    apply threshold_le
    exact ⟨by decide, 4, fun _ hk => small_bins hk (Or.inr ⟨ht,h10,by decide⟩)⟩
  refine ⟨threshold_one, ?_, ?_, ?_⟩
  · intro t ht h6
    apply Nat.le_antisymm _ (threshold_two_le H ht)
    apply threshold_le
    exact ⟨by decide, 3, fun _ hk => small_bins hk (Or.inl ⟨ht,h6,by decide⟩)⟩
  · intro t ht h9
    have := h3 t ht (by omega)
    have := threshold_two_le H (t := t) (by omega)
    omega
  · exact Nat.le_antisymm (h3 10 (by decide) (by decide))
      (corridor_lower H (t := 10) (by decide))

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! An integer realization of the 19 phases of Table II. We use q whole
copies of the witness, with a short alternating suffix for the residue.
Only the seven switchable phases require a cutoff. -/
namespace InfoTheory.PaperProofs.SymbolPairFCC

def color (a : ℕ) : Color := (decide (a%2=1), decide (a/2=1))

def shifts (L R : List ℕ) : List Phase :=
  (List.range L.length).map fun k i b =>
    color (((if b then R else L)[(i+k) % L.length]?).getD 0)

def steady : List Phase :=
  shifts [1,2,3,0] [1,2,3,0] ++ shifts [1,2,0,3,2,1,3,0] [1,2,0,3,2,1,3,0]

def moving : List Phase :=
  shifts [1,1,2,3,2,1,0] [0,1,2,3,2,3,0]

def norm (u : ℕ) := min u 1

set_option maxHeartbeats 3000000 in
theorem table_check : ∀ a : Fin 56, ∀ k : Fin 13, ∀ y z : Fin 2,
    26 + 2*y.val ≤ colCount steady a.val ((a.val+(k.val+1))%56) 0 0 +
      2*colCount moving a.val ((a.val+(k.val+1))%56) y.val z.val +
        2*(k.val+1) + 2*z.val := by decide +kernel

theorem endpoint (i h y z : ℕ) (hh : 1 ≤ h) (hh' : h ≤ 13) :
    26 + 2*norm y ≤ colCount steady (i%56) ((i+h)%56) 0 0 +
      2*colCount moving (i%56) ((i+h)%56) y z + 2*h + 2*norm z := by
  have normlt (u : ℕ) : norm u < 2 := by unfold norm; omega
  have h0 := table_check ⟨i%56,by omega⟩ ⟨h-1,by omega⟩ ⟨norm y,normlt _⟩ ⟨norm z,normlt _⟩
  dsimp only at h0
  have hp (u : ℕ) : (0 < norm u) = (0 < u) := by unfold norm; apply propext; omega
  rw [show h-1+1=h by omega, Nat.mod_add_mod] at h0
  simpa only [colCount, distinctAt, hp] using h0

theorem integrated (i h n y z : ℕ) (hh : 1 ≤ h) (hh' : h ≤ 13)
    (hy : y ≤ n) (hz : z ≤ n) :
    26*n + 2*y ≤ n*colCount steady (i%56) ((i+h)%56) 0 0 +
      2*mass moving n (i%56) ((i+h)%56) y z + n*(2*h) + 2*z := by
  induction n generalizing y z with
  | zero => omega
  | succ n ih =>
    specialize ih (y-1) (z-1) (by omega) (by omega)
    have he := endpoint i h y z hh hh'
    rw [mass_step, Nat.succ_mul n, Nat.succ_mul n]
    unfold norm at he
    omega

def sepBit (i : ℕ) := decide (i%2=1)
def extraBit (i : ℕ) := sepBit (i/2)
def residue (m i : ℕ) := pairs (extraBit i) (sepBit i) m ++ [sepBit i]

def parity (q m i y : ℕ) : Word :=
  sepBit i :: (frames steady q (i%56) 0 (sepBit i) ++
    (frames moving (2*q) (i%56) y (sepBit i) ++ residue m i))

theorem parity_length (q m i y : ℕ) : (parity q m i y).length = 26*q+2*m+21 := by
  have hlen (a b : Bool) (m : ℕ) : (pairs a b m).length = 2*m := by
    induction m <;> simp_all [pairs]; omega
  simp only [parity, List.length_cons, List.length_append, frames_length, residue,
    hlen, List.length_nil, show steady.length=12 by rfl, show moving.length=7 by rfl]
  omega

theorem residue_gain (m i j : ℕ) :
    let a := sepBit i != sepBit j
    let d := extraBit i != extraBit j
    walk a (diff (residue m i) (residue m j)) = 2*m*edge d a + bit a ∧
    lastBit a (diff (residue m i) (residue m j)) = a := by
  dsimp only
  unfold residue
  rw [diff_pairs, diff]
  let a := sepBit i != sepBit j
  let d := extraBit i != extraBit j
  change walk a (pairs d a m ++ [a]) = 2*m*edge d a + bit a ∧
    lastBit a (pairs d a m ++ [a]) = a
  induction m with
  | zero =>
    have : edge a a = bit a := by cases a <;> rfl
    simp [pairs, walk, lastBit, this]
  | succ m ih =>
    rw [pairs, List.cons_append, List.cons_append, walk, walk, lastBit, lastBit, ih.1,
      ih.2, edge_symm a d, Nat.mul_succ, Nat.add_mul]
    exact ⟨by omega,rfl⟩

theorem earned {q : ℕ} (hq : 1 ≤ q) (m i j y z : ℕ) :
    let a := sepBit i != sepBit j
    let d := extraBit i != extraBit j
    mass steady q (i%56) (j%56) 0 0 + mass moving (2*q) (i%56) (j%56) y z +
      40*bit a + 2*m*edge d a ≤
    credit (diff (parity q m i y) (parity q m j z)) + 19 +
      7*loss (2*q) y + 7*loss (2*q) z := by
  dsimp only
  have h1 := frames_bound steady q (i%56) (j%56) 0 0 (sepBit i) (sepBit j) hq
    (frames moving (2*q) (i%56) y (sepBit i) ++ residue m i)
    (frames moving (2*q) (j%56) z (sepBit j) ++ residue m j)
  have h2 := frames_bound moving (2*q) (i%56) (j%56) y z (sepBit i) (sepBit j)
    (by omega) (residue m i) (residue m j)
  rw [show steady.length = 12 by rfl, show loss q 0 = 0 by simp [loss]] at h1
  obtain ⟨hw,hl⟩ := residue_gain m i j
  rw [show moving.length = 7 by rfl, hw] at h2
  rw [parity, parity, diff, credit, frames_end, frames_end, hl, Nat.min_self]
  omega

def clip (q u : ℕ) := min (2*q) (u-20)

theorem corridor_score {q m T : ℕ} (hq : 1 ≤ q) (hm : m ≤ 12) (hT : 2*q+42 ≤ T)
    (i h u v : ℕ) (hu : u<T) (hh : 1 ≤ h) (hh' : h ≤ 13) (D : ℕ)
    (hD : 2 ≤ D) (hg : h*T + v ≤ D+u) :
    26*q+2*m+23 ≤ D + credit (diff (parity q m i (clip q u))
      (parity q m (i+h) (clip q v))) := by
  let y := clip q u
  let z := clip q v
  have he := earned hq m i (i+h) y z
  rw [mass_const] at he
  have hw := integrated i h (2*q) y z hh hh' (Nat.min_le_left _ _) (Nat.min_le_left _ _)
  rw [Nat.mul_assoc 2 q, Nat.mul_assoc 2 q, Nat.mul_comm q (2*h), Nat.mul_assoc 2 h q,
      Nat.mul_comm h q] at hw
  let a := sepBit i != sepBit (i+h)
  let d := extraBit i != extraBit (i+h)
  let g := credit (diff (parity q m i y) (parity q m (i+h) z))
  have hmain : 26*q + y + 40*bit a + 2*m*edge d a ≤
      g + 19 + 7*loss (2*q) y + 7*loss (2*q) z + 2*(q*h) + z := by
    unfold g a d
    omega
  clear he hw
  change 26*q+2*m+23 ≤ D + g
  have hcut : (y = 2*q ∧ z = 0) ∨ u+z+2*q+20 ≤ T+v+y := by
    unfold y z clip
    omega
  have hl (w : ℕ) : loss (2*q) w ≤ 1 := by unfold loss; split <;> omega
  have hly := hl y
  have hlz := hl z
  have hext : y = 2*q ∧ z = 0 → loss (2*q) y = 0 ∧ loss (2*q) z = 0 := by
    rintro ⟨hy,hz⟩
    simp [hy,hz,loss]
  have hwide : 2*(q*h) + z + 42*h + 1 ≤ D + y + 42 := by
    have hp := Nat.mul_le_mul_left (h-1) hT
    rw [Nat.mul_add, Nat.mul_comm (h-1) (2*q), Nat.mul_sub, Nat.mul_one,
      Nat.mul_assoc, Nat.mul_comm (h-1) 42, Nat.mul_sub, Nat.mul_one] at hp
    have ht := Nat.mul_le_mul_left q hh
    rw [Nat.mul_one] at ht
    rw [show h*T=(h-1)*T+T by
      rw [Nat.sub_mul, Nat.one_mul]
      have := Nat.mul_le_mul_right T hh
      rw [Nat.one_mul] at this
      omega] at hg
    omega
  rcases show h=1 ∨ h=2 ∨ h≥3 by omega with h1|h2|h3
  · have ha : a = true := by
      unfold a sepBit
      simp only [h1]
      by_cases hc : i%2=1 <;> simp [hc, show (i+1)%2=1 ↔ ¬i%2=1 by omega]
    rw [ha, bit, show edge d true = 1 by cases d <;> rfl, Nat.mul_one, h1,
      Nat.mul_one] at hmain
    rw [h1, Nat.one_mul] at hg
    omega
  · have hd : d = true := by
      unfold d extraBit sepBit
      simp only [h2]
      by_cases hc : i/2%2=1 <;> simp [hc] <;> omega
    rw [hd, show edge true a = 1 by rfl, Nat.mul_one] at hmain
    rw [h2, Nat.mul_two] at hmain
    rw [h2, Nat.mul_two] at hwide
    rw [h2, Nat.mul_comm 2 T] at hg
    omega
  · omega

theorem corridor_code {k t T : ℕ} (hk : 2 ≤ k) (ht : 24 ≤ t)
    (hT : (2*t+12)/13 + 40 ≤ T) : redundancy k t T ≤ 2*t-1 := by
  let q := (t-11)/13
  let m := (t-11)%13
  have hq : 1 ≤ q := by unfold q; omega
  have hm : m ≤ 12 := by unfold m; omega
  have he : t = 13*q+m+11 := by unfold m q; omega
  have hp : 2*q+42 ≤ T := by omega
  apply minimum_le
  let p := fun x => parity q m (wt x/T) (clip q (wt x%T))
  apply ordered_feasible p
  · intro x
    unfold p
    rw [parity_length]
    omega
  intro x y hx hy hb
  have h := hx.trans hy.symm
  rw [dist_append h]
  apply Nat.le_trans _ (credit_le _ _ (by rw [diff_len h]; omega))
  change 2*t+1 ≤ dpair x y + credit (diff (p x) (p y))
  let i := wt x / T
  let d := wt y / T - i
  have hd : wt y / T = i+d := by unfold d i; omega
  have hd1 : 1 ≤ d := by unfold d i; omega
  by_cases hd2 : d ≤ 13
  · have hx' := Nat.mod_add_div (wt x) T
    have hy' := Nat.mod_add_div (wt y) T
    rw [hd, Nat.mul_add, Nat.mul_comm T d] at hy'
    have hg : d*T + wt y%T ≤ dpair x y + wt x%T := by
      have := wt_le_add h
      unfold i at hy'
      omega
    have hn : x ≠ y := by intro hxy; rw [hxy] at hb; omega
    unfold p
    rw [hd, show 2*t+1 = 26*q+2*m+23 by omega]
    exact corridor_score hq hm hp i d _ _ (Nat.mod_lt _ (by omega)) hd1 hd2 _
      (dpair_two h (by omega) hn) hg
  · have := bin_gap h (d := 13) (T := T) (by omega) (by change i + 13 + 1 ≤ wt y / T; omega)
    omega

theorem corridor_upper {t : ℕ} (ht : 2 ≤ t) :
    threshold t ≤ (2*t+12)/13 + 40 := by
  by_cases h24 : 24 ≤ t
  · exact threshold_le (plateau_of_upper (by omega) (fun k hk => corridor_code
      (by omega) h24 (Nat.le_refl _)))
  have := four_threshold ht
  omega

end InfoTheory.PaperProofs.SymbolPairFCC
end
