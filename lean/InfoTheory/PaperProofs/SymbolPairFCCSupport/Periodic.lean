module
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Core

@[expose] public section

section
/-! Carry finite distance checks to all lengths and widths. -/
namespace InfoTheory.PaperProofs.SymbolPairFCC

def credit : Word → ℕ
  | [] => 0
  | a :: xs => walk a xs + min (bit a) (bit (lastBit a xs))

theorem credit_le (x y : Word) (hx : 0 < x.length) :
    wt x + credit y ≤ wt (x ++ y) := by
  cases x with
  | nil => simp at hx
  | cons a xs =>
    cases y with
    | nil => simp [credit]
    | cons b ys =>
      rw [credit, ← Nat.add_assoc]
      exact worst_boundary_gain a b xs ys

def certified (t B r P : ℕ) (C : ℕ → Word) : Prop :=
  (∀ a < P, (C a).length = r) ∧
  (∀ a < P, ∀ b < P, a < b →
    2*t+1 ≤ max 2 ((min (b-a) (P-(b-a)) - 1)*B + 1) + credit (diff (C a) (C b)))

theorem periodic {k t T B r P : ℕ} (hk : 2 ≤ k) (hT : 1 ≤ T)
    (hB : B ≤ T) (hp : 1 ≤ P) (hgap : 2*t ≤ (P-1)*B)
    (C : ℕ → Word) (hc : certified t B r P C) : redundancy k t T ≤ r := by
  apply minimum_le
  apply ordered_feasible (fun x => C (wt x / T % P)) (fun _ => hc.1 _ (Nat.mod_lt _ hp))
  intro x y hx hy hb
  have h := hx.trans hy.symm
  rw [dist_append h]
  apply Nat.le_trans _ (credit_le _ _ (by rw [diff_len h]; omega))
  let i := wt x / T
  let j := wt y / T
  change i < j at hb
  change 2*t+1 ≤ dpair x y + credit (diff (C (i%P)) (C (j%P)))
  have hi := Nat.mod_lt i hp
  have hj := Nat.mod_lt j hp
  have hd : i / P ≤ j / P := Nat.div_le_div_right (Nat.le_of_lt hb)
  have hsame : i / P = j / P ∧ j-i = j%P-i%P ∧ i%P < j%P ∨
      i / P + 1 ≤ j / P ∧ P + j%P ≤ j-i + i%P := by
    have h1 := Nat.mod_add_div i P
    have h2 := Nat.mod_add_div j P
    by_cases he : i / P = j / P
    · rw [he] at h1
      omega
    · have hm := Nat.mul_le_mul_left P (show i / P + 1 ≤ j / P by omega)
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
  have lower (d : ℕ) (hd' : d ≤ j-i) : max 2 ((d-1)*B+1) ≤ dpair x y := by
    have hn : x ≠ y := by intro he; unfold i j at hb; rw [he] at hb; omega
    have htwo := dpair_two h (by omega) hn
    have hg := bin_gap (d := d-1) h hT (show i + (d-1) + 1 ≤ j by omega)
    have := Nat.mul_le_mul_left (d-1) hB
    omega
  rcases Nat.lt_trichotomy (i%P) (j%P) with hlt | he | hgt
  · exact Nat.le_trans (hc.2 _ hi _ hj hlt) (Nat.add_le_add_right (lower _ (by omega)) _)
  · have := lower P (by omega)
    omega
  · rw [diff_comm]
    exact Nat.le_trans (hc.2 _ hj _ hi hgt) (Nat.add_le_add_right (lower _ (by omega)) _)

def table (L : List String) (a : ℕ) := (L[a]?.getD "").toList.map (· == '1')
def checkBook (t B r : ℕ) (L : List String) :=
  (List.range L.length).all fun a =>
    (table L a).length == r &&
    (List.range L.length).all fun b =>
      a >= b || decide (2*t+1 ≤ max 2 ((min (b-a) (L.length-(b-a)) - 1)*B + 1) +
        credit (diff (table L a) (table L b)))

theorem book_bound {k t T B r : ℕ} (hk : 2 ≤ k) (hT : 1 ≤ T)
    (hB : B ≤ T) (L : List String) (hp : 1 ≤ L.length) (hgap : 2*t ≤ (L.length-1)*B)
    (hc : checkBook t B r L = true) : redundancy k t T ≤ r := by
  apply periodic hk hT hB hp hgap (table L)
  simp only [checkBook, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  refine ⟨fun a ha => (hc a ha).1, ?_⟩
  intro a ha b hb hab
  exact ((hc a ha).2 b hb).resolve_left (by omega)

theorem book_2_1 {k T : ℕ} (hk : 2 ≤ k) (hT : 1 ≤ T) :
    redundancy k 2 T ≤ 4 := by
  refine book_bound hk (by omega) hT
    [
      "0000", "0101", "1010", "1100",
      "0011", "1001", "1110"] (by decide) (by decide) ?_
  decide +kernel

theorem book_3_1 {k T : ℕ} (hk : 2 ≤ k) (hT : 1 ≤ T) :
    redundancy k 3 T ≤ 6 := by
  refine book_bound hk (by omega) hT
    [
      "000000", "010101", "111010", "001111",
      "100001", "110100", "011011", "101110"] (by decide) (by decide) ?_
  decide +kernel

theorem book_4_1 {k T : ℕ} (hk : 2 ≤ k) (hT : 1 ≤ T) :
    redundancy k 4 T ≤ 8 := by
  refine book_bound hk (by omega) hT
    [
      "00000000", "01010110", "10011101", "11001011",
      "01111000", "00100010", "10110111", "11101101",
      "01011110", "00001000", "11000011", "10010101",
      "00100110", "01111100", "11101001", "10110011"] (by decide) (by decide) ?_
  decide +kernel

theorem book_5_2 {k T : ℕ} (hk : 2 ≤ k) (hT : 2 ≤ T) :
    redundancy k 5 T ≤ 9 := by
  refine book_bound hk (by omega) hT
    [
      "000000000", "101010101", "010111110", "111100011",
      "001001000", "100011101", "011110110", "110101011"] (by decide) (by decide) ?_
  decide +kernel

theorem book_6_2 {k T : ℕ} (hk : 2 ≤ k) (hT : 2 ≤ T) :
    redundancy k 6 T ≤ 11 := by
  refine book_bound hk (by omega) hT
    [
      "00000000000", "10101101101", "01110110110", "11000011011",
      "00011001100", "10110100001", "01101111010", "11011010111"] (by decide) (by decide) ?_
  decide +kernel

theorem book_5_1 {k T : ℕ} (hk : 2 ≤ k) (hT : 1 ≤ T) :
    redundancy k 5 T ≤ 11 := by
  refine book_bound hk (by omega) hT
    [
      "00000000000", "11111100110", "01110011011", "11010110001",
      "10001001110", "10100010100", "00111111101", "01011000011",
      "11101101000", "10010111010", "01100110111", "11001011101"] (by decide) (by decide) ?_
  decide +kernel

theorem book_7_3 {k T : ℕ} (hk : 2 ≤ k) (hT : 3 ≤ T) :
    redundancy k 7 T ≤ 13 := by
  refine book_bound hk (by omega) hT
    [
      "0000000000000", "1010101011101", "0101110110010", "1110011100111",
      "0011101001000", "1000000111101", "0110110010110", "1101011101011"] (by decide) (by decide) ?_
  decide +kernel

theorem book_8_3 {k T : ℕ} (hk : 2 ≤ k) (hT : 3 ≤ T) :
    redundancy k 8 T ≤ 15 := by
  refine book_bound hk (by omega) hT
    [
      "000000000000000", "101011011010101", "011110100101110", "110100001111011",
      "000001111010000", "101111000000101", "011010010111010", "110101101101111"] (by decide) (by decide) ?_
  decide +kernel

theorem book_9_3 {k T : ℕ} (hk : 2 ≤ k) (hT : 3 ≤ T) :
    redundancy k 9 T ≤ 17 := by
  refine book_bound hk (by omega) hT
    [
      "00000000000000000", "11110110101011011", "01011101110110110", "10101011011100001",
      "00000100101001100", "11010010000010111", "01111001011111010", "10101111110101101"] (by decide) (by decide) ?_
  decide +kernel

theorem book_10_3 {k T : ℕ} (hk : 2 ≤ k) (hT : 3 ≤ T) :
    redundancy k 10 T ≤ 19 := by
  refine book_bound hk (by omega) hT
    [
      "0000000000000000000", "1110110111101101011", "0101101101010111100", "1011000000111010111",
      "0110011010000001010", "1000101101101100001", "0011110111010110110", "1101011010111011101"] (by decide) (by decide) ?_
  decide +kernel

/- The two coset constructions. At even interior positions 2,4,...,2m
the extra coset bit flips the base bit. The last pair stays unchanged. -/

def pairs (b c : Bool) : ℕ → Word
  | 0 => []
  | n+1 => b :: c :: pairs b c n

def coset (m n i : ℕ) : Word :=
  let a := decide (i % 2 = 1)
  let b := decide (i / 2 % 2 = 1)
  let c := a != decide (4 ≤ i)
  a :: (pairs b c m ++ pairs b a (n+1))

theorem coset_length (m n i : ℕ) : (coset m n i).length = 2*(m+n+2)-1 := by
  have hn (a b : Bool) (k : ℕ) : (pairs a b k).length = 2*k := by
    induction k <;> simp_all [pairs]; omega
  simp only [coset, List.length_cons, List.length_append, hn]
  omega

theorem edge_symm (a b : Bool) : edge a b = edge b a := by
  cases a <;> cases b <;> rfl

theorem coset_credit (a b c z : Bool) (m n : ℕ) :
    walk z (pairs b c m ++ pairs b a (n+1)) =
      edge z b + 2*m*edge b c + (2*n+1)*edge b a ∧
    lastBit z (pairs b c m ++ pairs b a (n+1)) = a := by
  induction m generalizing z with
  | zero =>
    have hbase : walk a (pairs b a n) = 2*n*edge b a ∧ lastBit a (pairs b a n) = a := by
      induction n with
      | zero => simp [pairs, walk, lastBit]
      | succ n ih =>
        rw [pairs, walk, walk, lastBit, lastBit, ih.1, ih.2, edge_symm a b,
          Nat.mul_succ, Nat.add_mul]
        exact ⟨by omega, rfl⟩
    rw [pairs, List.nil_append, pairs, walk, walk, lastBit, lastBit, hbase.1,
      hbase.2, Nat.add_mul, Nat.one_mul, Nat.mul_zero, Nat.zero_mul]
    exact ⟨by omega, rfl⟩
  | succ m ih =>
    specialize ih c
    rw [pairs, List.cons_append, List.cons_append, walk, walk, lastBit, lastBit,
      ih.1, ih.2, edge_symm c b, Nat.mul_succ, Nat.add_mul (2*m) 2]
    exact ⟨by omega, rfl⟩

theorem diff_pairs (a b c d : Bool) (m : ℕ) (x y : Word) :
    diff (pairs a b m ++ x) (pairs c d m ++ y) =
      pairs (a != c) (b != d) m ++ diff x y := by
  induction m <;> simp_all [pairs, diff]

def evenDiff (i j : ℕ) := decide (i%2 = 1) != decide (j%2 = 1)
def oddDiff (i j : ℕ) := evenDiff (i/2) (j/2)
def flipDiff (i j : ℕ) :=
  (decide (i%2 = 1) != decide (4 ≤ i)) != (decide (j%2 = 1) != decide (4 ≤ j))

theorem coset_score (m n i j : ℕ) :
    credit (diff (coset m n i) (coset m n j)) =
      2*m*edge (oddDiff i j) (flipDiff i j) +
      (2*n+2)*edge (oddDiff i j) (evenDiff i j) + bit (evenDiff i j) := by
  let a := evenDiff i j
  let b := oddDiff i j
  let c := flipDiff i j
  have h := diff_pairs (decide (i/2%2 = 1)) (decide (i%2 = 1))
    (decide (j/2%2 = 1)) (decide (j%2 = 1)) (n+1) [] []
  simp only [List.append_nil, diff] at h
  unfold coset
  dsimp only
  rw [diff, diff_pairs, h]
  change credit (a :: (pairs b c m ++ pairs b a (n+1))) =
    2*m*edge b c + (2*n+2)*edge b a + bit a
  obtain ⟨hw,hl⟩ := coset_credit a b c a m n
  rw [credit, hw, hl, edge_symm a b, Nat.min_self, Nat.add_mul, Nat.add_mul]
  omega

theorem four_words {t T k : ℕ} (ht : 2 ≤ t) (hT : 2 ≤ T)
    (h : 2*t ≤ 3*T) (hk : 2 ≤ k) : redundancy k t T ≤ 2*t-1 := by
  let m := 0
  let n := t-2-m
  have he : m+n+2 = t := by unfold n m; omega
  apply periodic hk (by omega) (Nat.le_refl T) (P := 4) (by decide) (by
    change 2*t ≤ 3*T
    omega) (coset m n)
  constructor
  · intro i _
    rw [coset_length, he]
  intro i hi j hj hij
  have ht' : ∀ i j : Fin 4, i.val < j.val →
      let i := i.val
      let j := j.val
      let d := min (j-i) (4-(j-i))
      edge (oddDiff i j) (evenDiff i j) = 1 ∧ (d = 1 → bit (evenDiff i j) = 1) := by decide +kernel
  have hs := ht' ⟨i,hi⟩ ⟨j,hj⟩ hij
  dsimp only at hs
  rw [coset_score]
  rw [hs.1]
  have : m = 0 := rfl
  rw [this, Nat.mul_zero, Nat.zero_mul, Nat.mul_one]
  by_cases h1 : min (j-i) (4-(j-i)) = 1
  · have := hs.2 h1
    omega
  have hm := Nat.mul_le_mul_right T (show 1 ≤ min (j-i) (4-(j-i))-1 by omega)
  rw [Nat.one_mul] at hm
  omega

theorem eight_words {t T k : ℕ} (ht : 4 ≤ t)
    (h : 2*t+2 ≤ 5*T) (hk : 2 ≤ k) : redundancy k t T ≤ 2*t-1 := by
  let m := min (T-1) (t-2)
  let n := t-2-m
  have he : m+n+2 = t := by unfold n m; omega
  apply periodic hk (by omega) (Nat.le_refl T) (P := 8) (by decide) (by
    change 2*t ≤ 7*T
    omega) (coset m n)
  constructor
  · intro i _
    rw [coset_length, he]
  intro i hi j hj hij
  have ht' : ∀ i j : Fin 8, i.val < j.val →
      let i := i.val
      let j := j.val
      let d := min (j-i) (8-(j-i))
        let x := edge (oddDiff i j) (flipDiff i j)
        let y := edge (oddDiff i j) (evenDiff i j)
        let z := bit (evenDiff i j)

        (d=1 ∧ x=1 ∧ y=1 ∧ z=1) ∨ (d=2 ∧ x=1 ∧ y=1) ∨
        (d=3 ∧ y=1 ∧ z=1) ∨ (d=4 ∧ x=1 ∧ y=0) := by decide +kernel
  have hs := ht' ⟨i,hi⟩ ⟨j,hj⟩ hij
  dsimp only at hs
  rw [coset_score]
  rcases hs with ⟨h1,x,y,z⟩ | ⟨h2,x,y⟩ | ⟨h3,y,z⟩ | ⟨h4,x,y⟩
  · rw [h1, x, y, z, Nat.mul_one, Nat.mul_one]
    omega
  · rw [h2, x, y, Nat.mul_one, Nat.mul_one]
    change 2*t+1 ≤ max 2 (1*T+1) + _
    rw [Nat.one_mul]
    omega
  · rw [h3, y, z, Nat.mul_one]
    change 2*t+1 ≤ max 2 (2*T+1) + _
    unfold m at *
    omega
  · rw [h4, x, y, Nat.mul_one, Nat.mul_zero]
    change 2*t+1 ≤ max 2 (3*T+1) + _
    unfold m at *
    omega

theorem plateau_of_upper {T t : ℕ} (hT : 1 ≤ T)
    (h : ∀ k ≥ T+1, redundancy k t T ≤ 2*t-1) : Plateau t T := by
  exact ⟨hT, T+1, fun k hk => Nat.le_antisymm (h k hk) (first_bit_min t hT hk)⟩

theorem four_threshold {t : ℕ} (ht : 2 ≤ t) :
    threshold t ≤ max 2 ((2*t+2)/3) := by
  apply threshold_le
  apply plateau_of_upper (by omega)
  intro k hk
  exact four_words ht (by omega) (by omega) (by omega)

theorem eight_threshold {t : ℕ} (ht : 4 ≤ t) :
    threshold t ≤ (2*t+6)/5 := by
  apply threshold_le
  apply plateau_of_upper (by omega)
  intro k hk
  exact eight_words ht (by omega) (by omega)

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Realizing an integer number of two-bit colors as a single parity word.
Alternating components guarantee one pair difference for each unequal
color, except at the last position and at changes of endpoint. -/
namespace InfoTheory.PaperProofs.SymbolPairFCC

abbrev Color := Bool × Bool
def xorColor (a b : Color) : Color := (a.1 ^^ b.1, a.2 ^^ b.2)
abbrev Phase := ℕ → Bool → Color

def component (c : Color) (b : Bool) := if b then c.1 else c.2
def output (s : Phase) (i y : ℕ) (b : Bool) := component (s i (decide (0<y))) b

def tape (s : Phase) (i : ℕ) : ℕ → ℕ → Bool → Word
  | 0, _, _ => []
  | n+1, y, b => output s i y b :: tape s i n (y-1) (!b)

def distinctAt (s : Phase) (i j y z : ℕ) :=
  bit (s i (decide (0<y)) != s j (decide (0<z)))

def hits (s : Phase) (i j : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, y, z => distinctAt s i j y z + hits s i j n (y-1) (z-1)

def loss (n y : ℕ) := if 0 < y ∧ y < n then 1 else 0

theorem tape_length (s : Phase) (n i y : ℕ) (b : Bool) :
    (tape s i n y b).length = n := by
  induction n generalizing y b with
  | zero => rfl
  | succ n ih => rw [tape, List.length_cons, ih]

theorem distinct_le (s : Phase) (i j y z : ℕ) :
    distinctAt s i j y z ≤ 1 := by
  unfold distinctAt
  generalize (s i (decide (0<y)) != s j (decide (0<z))) = d
  cases d <;> decide

theorem charge_switch (s : Phase) (i j y z : ℕ) (b : Bool) :
    distinctAt s i j y z ≤
      edge (output s i y b != output s j z b)
           (output s i (y-1) (!b) != output s j (z-1) (!b)) +
      (if y=1 then 1 else 0) + (if z=1 then 1 else 0) := by
  have h := distinct_le s i j y z
  by_cases hy : y = 1
  · rw [ite_eq_left hy]; omega
  by_cases hz : z = 1
  · rw [ite_eq_left hz]; omega
  have e : ∀ a c : Color, ∀ t : Bool,
      bit (a != c) ≤ edge (component a t != component c t)
        (component a (!t) != component c (!t)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ t
    cases a <;> cases b <;> cases c <;> cases d <;> cases t <;> decide
  simp only [output, show (0<y-1) = (0<y) by apply propext; omega,
    show (0<z-1) = (0<z) by apply propext; omega, ite_eq_right hy, ite_eq_right hz, Nat.add_zero]
  exact e _ _ _

theorem hits_bound (s : Phase) (n i j y z : ℕ) (b : Bool) :
    hits s i j (n+1) y z ≤ 1 + loss (n+1) y + loss (n+1) z +
      walk (output s i y b != output s j z b)
        (diff (tape s i n (y-1) (!b)) (tape s j n (z-1) (!b))) := by
  induction n generalizing y z b with
  | zero =>
    rw [hits, hits]
    have := distinct_le s i j y z
    omega
  | succ n ih =>
    have hl (u : ℕ) : loss (n+1+1) u = (if u=1 then 1 else 0) + loss (n+1) (u-1) := by
      unfold loss
      split <;> split <;> split <;> omega
    rw [hits, tape, tape, diff, walk, hl y, hl z]
    specialize ih (y-1) (z-1) (!b)
    have := charge_switch s i j y z b
    omega

theorem path_bound (s : Phase) (n i j y z : ℕ) (a : Bool) (hn : 1 ≤ n) :
    hits s i j n y z + 2*bit a ≤ 1 + loss n y + loss n z +
      path a (diff (tape s i n y false) (tape s j n z false)) a := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1, by omega⟩
  have hl (c : Bool) : bit a ≤ edge a c := by cases a <;> cases c <;> decide
  have hr (c : Bool) : bit a ≤ edge c a := by cases a <;> cases c <;> decide
  have h := hits_bound s m i j y z false
  rw [tape, tape, diff, path_cons]
  unfold path
  let d := output s i y false != output s j z false
  let w := diff (tape s i m (y-1) true) (tape s j m (z-1) true)
  change hits s i j (m+1) y z + 2*bit a ≤ 1 + loss (m+1) y + loss (m+1) z +
    (edge a d + (walk d w + edge (lastBit d w) a))
  change hits s i j (m+1) y z ≤ 1 + loss (m+1) y + loss (m+1) z + walk d w at h
  specialize hl d
  specialize hr (lastBit d w)
  omega

def frames (ss : List Phase) (n i y : ℕ) (a : Bool) : Word :=
  ss.flatMap (fun s => tape s i n y false ++ [a])

def mass (ss : List Phase) (n i j y z : ℕ) : ℕ :=
  (ss.map fun s => hits s i j n y z).sum

theorem frames_length (ss : List Phase) (n i y : ℕ) (a : Bool) :
    (frames ss n i y a).length = ss.length * (n+1) := by
  induction ss with
  | nil => simp [frames]
  | cons s ss ih =>
    unfold frames at *
    simp [tape_length, ih, Nat.succ_mul]; omega

theorem walk_bridge (a : Bool) (x y : Word) :
    walk a (x ++ a :: y) = path a x a + walk a y := by
  suffices ∀ b, walk b (x ++ a :: y) = path b x a + walk a y from this a
  induction x with
  | nil => simp [walk]
  | cons c x ih =>
    intro b
    rw [List.cons_append, walk, path_cons, ih, Nat.add_assoc]

theorem frames_step (s : Phase) (ss : List Phase) (n i y : ℕ) (a : Bool) (x : Word) :
    frames (s::ss) n i y a ++ x =
      tape s i n y false ++ a :: (frames ss n i y a ++ x) := by
  simp [frames]

theorem mass_cons (s : Phase) (ss : List Phase) (n i j y z : ℕ) :
    mass (s::ss) n i j y z = hits s i j n y z + mass ss n i j y z := by
  simp [mass]

theorem frames_bound (ss : List Phase) (n i j y z : ℕ) (a b : Bool)
    (hn : 1 ≤ n) (x x' : Word) :
    mass ss n i j y z + ss.length * (2*bit (a != b)) + walk (a != b) (diff x x') ≤
      ss.length * (1 + loss n y + loss n z) +
      walk (a != b) (diff (frames ss n i y a ++ x) (frames ss n j z b ++ x')) := by
  induction ss with
  | nil => simp [frames, mass]
  | cons s ss ih =>
    rw [mass_cons, List.length_cons, Nat.succ_mul ss.length, Nat.succ_mul ss.length, frames_step, frames_step,
      diff_append (by rw [tape_length, tape_length]), diff, walk_bridge]
    have := path_bound s n i j y z (a != b) hn
    omega

theorem frames_end (ss : List Phase) (n i j y z : ℕ) (a b : Bool) (x x' : Word) :
    lastBit (a != b) (diff (frames ss n i y a ++ x) (frames ss n j z b ++ x')) =
      lastBit (a != b) (diff x x') := by
  have hl (u v : Word) (c d : Bool) : lastBit c (u ++ d :: v) = lastBit d v := by
    induction u generalizing c with
    | nil => rfl
    | cons e u ih => exact ih e
  induction ss with
  | nil => simp [frames]
  | cons s ss ih =>
    rw [frames_step, frames_step, diff_append (by rw [tape_length, tape_length]),
      diff, hl, ih]

def colCount (ss : List Phase) (i j y z : ℕ) : ℕ :=
  (ss.map fun s => distinctAt s i j y z).sum

theorem mass_step (ss : List Phase) (n i j y z : ℕ) :
    mass ss (n+1) i j y z =
      colCount ss i j y z + mass ss n i j (y-1) (z-1) := by
  induction ss with
  | nil => simp [mass, colCount]
  | cons s ss ih =>
    rw [mass_cons, hits, ih, mass_cons]
    simp only [colCount, List.map_cons, List.sum_cons]
    omega

theorem mass_const (ss : List Phase) (n i j : ℕ) :
    mass ss n i j 0 0 = n * colCount ss i j 0 0 := by
  induction n with
  | zero =>
    induction ss <;> simp_all [mass, hits]
  | succ n ih => rw [mass_step, Nat.succ_mul, Nat.zero_sub, ih, Nat.add_comm]

end InfoTheory.PaperProofs.SymbolPairFCC
end
