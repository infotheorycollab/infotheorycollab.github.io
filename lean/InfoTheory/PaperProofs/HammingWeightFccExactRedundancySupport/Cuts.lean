import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Chain

/-!
# Integer-weighted odd cuts

Append one auxiliary binary label to each parity word. Its extra distance
raises every odd total to the next even integer. The ordinary weighted
binary cut inequality applied to all coordinates including this one gives
the parity slack even when some required distances are negative.
-/

noncomputable section
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
open InfoTheory.PaperProofs.HammingWeightSquareRoot Finset

variable {T t k m r M : ℕ}

def pairs (m : ℕ) (w : ℕ → ℕ) (f : ℕ → ℕ → ℕ) :=
  ∑ j ∈ range m, ∑ i ∈ range j, w i * w j * f i j

theorem pairs_add (m : ℕ) (w : ℕ → ℕ) (f g : ℕ → ℕ → ℕ) :
    pairs m w (fun i j => f i j + g i j) = pairs m w f + pairs m w g := by
  simp only [pairs, mul_add, sum_add_distrib]

theorem pairs_const (m : ℕ) (w : ℕ → ℕ) (a : ℕ) :
    pairs m w (fun _ _ => a) = pairs m w (fun _ _ => 1) * a := by
  simp only [pairs, mul_one, sum_mul]

theorem pairs_le (m : ℕ) (w : ℕ → ℕ) {f g : ℕ → ℕ → ℕ}
    (h : ∀ i j, i < j → f i j ≤ g i j) :
    pairs m w f ≤ pairs m w g := by
  exact sum_le_sum fun j _ => sum_le_sum fun i hi =>
    Nat.mul_le_mul_left _ (h _ _ (mem_range.mp hi))

theorem pair_weight (m : ℕ) (w : ℕ → ℕ) :
    2 * pairs m w (fun _ _ => 1) + (∑ i ∈ range m, w i ^ 2) =
      (∑ i ∈ range m, w i) ^ 2 := by
  simp only [pairs, mul_one]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ (fun i => w i ^ 2), sum_range_succ w,
      ← sum_mul]
    nlinarith

def groupWt (m : ℕ) (w : ℕ → ℕ) (b : ℕ → Bool) (a : Bool) :=
  ∑ i ∈ range m, if b i = a then w i else 0

def mismatch (b : ℕ → Bool) (i j : ℕ) : ℕ := if b i ≠ b j then 1 else 0

theorem cut_eq (m : ℕ) (w : ℕ → ℕ) (b : ℕ → Bool) :
    pairs m w (mismatch b) = groupWt m w b true * groupWt m w b false := by
  induction m with
  | zero => simp [pairs, groupWt]
  | succ m ih =>
    have h : (∑ i ∈ range m, w i * w m * mismatch b i m) =
        groupWt m w b (!(b m)) * w m := by
      unfold groupWt
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      unfold mismatch
      cases b i <;> cases b m <;> simp
    rw [show pairs (m+1) w (mismatch b) = pairs m w (mismatch b) +
      groupWt m w b (!(b m)) * w m by unfold pairs; rw [sum_range_succ, h], ih]
    unfold groupWt
    rw [sum_range_succ (fun i => if b i = true then w i else 0) m,
      sum_range_succ (fun i => if b i = false then w i else 0) m]
    cases b m <;> simp <;> ring

theorem cut_bound (w : ℕ → ℕ) (hs : ∑ i ∈ range m, w i = 2*M+1) (b : ℕ → Bool) :
    pairs m w (mismatch b) ≤ M*(M+1) := by
  rw [cut_eq]
  have h : groupWt m w b true + groupWt m w b false = 2*M+1 := by
    rw [← hs]
    unfold groupWt
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases b i <;> simp
  generalize groupWt m w b true = x, groupWt m w b false = y at *
  rcases le_or_gt x M with h'|h'
  · nlinarith [Nat.mul_le_mul (show M+1 ≤ y by omega) h']
  · have hy : y ≤ M := by omega
    nlinarith

theorem plotkin (w : ℕ → ℕ) (hs : ∑ i ∈ range m, w i = 2*M+1)
    (p : ℕ → Word r) :
    pairs m w (fun i j => hammingDist (p i) (p j)) ≤ M*(M+1)*r := by
  have hx : pairs m w (fun i j => hammingDist (p i) (p j)) =
      ∑ u : Fin r, pairs m w (mismatch fun i => p i u) := by
    simp only [pairs, hammingDist, card_filter, mul_sum, mismatch]
    simp_rw [sum_comm (s := range _) (t := (univ : Finset (Fin r)))]
  rw [hx]
  exact (sum_le_sum (s := univ) fun u _ => cut_bound w hs (fun i => p i u)).trans
    (by simp [mul_comm])

def parity (p : ℕ → Word r) (x : ℕ) : Bool :=
  decide ((hammingWt (p x) + x)%2 = 1)

theorem wt_pair (a b : Word r) :
    (hammingWt a + hammingWt b)%2 = hammingDist a b % 2 := by
  have hx : hammingWt a + hammingWt b =
      hammingDist a b + 2*(∑ i, if a i = true ∧ b i = true then 1 else 0) := by
    simp only [hammingWt, hammingDist, card_filter, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by cases a i <;> cases b i <;> simp
  omega

theorem parity_slack (p : ℕ → Word r) {a b : ℕ}
    (h : 2*t+1 ≤ natDist a b + hammingDist (p a) (p b)) :
    2*t+2 ≤ natDist a b + (hammingDist (p a) (p b) + mismatch (parity p) a b) := by
  have hx := wt_pair (p a) (p b)
  unfold natDist at *
  unfold mismatch
  split
  · omega
  · rename_i he
    have he' : (hammingWt (p a)+a)%2 = 1 ↔ (hammingWt (p b)+b)%2 = 1 := by
      simpa [parity] using not_not.mp he
    omega

def splitPoint (T k i : ℕ) := T*i + if i < k then T-1 else 0

theorem split_div (hT : 0 < T) (k i : ℕ) : splitPoint T k i / T = i := by
  unfold splitPoint
  rw [Nat.mul_add_div hT, Nat.div_eq_of_lt (by split <;> omega), add_zero]

theorem split_mono (hT : 0 < T) (k : ℕ) : StrictMono (splitPoint T k) := by
  intro i j hij
  have := Nat.mul_le_mul_left T (show i+1 ≤ j from hij)
  rw [Nat.mul_succ] at this
  unfold splitPoint
  split_ifs <;> omega

theorem odd_cut (hT : 0 < T) (t m k : ℕ) (w : ℕ → ℕ) (hs : ∑ i ∈ range m, w i = 2*M+1) :
    pairs m w (fun _ _ => 1) * (2*t+2) ≤
      pairs m w (fun i j => splitPoint T k j - splitPoint T k i) +
      M*(M+1)*(Limit T t+1) := by
  obtain ⟨p, hp⟩ := (stabilization hT t).2.2.1
  let x := splitPoint T k
  have h (i j : ℕ) (hij : i < j) : 2*t+2 ≤ x j - x i +
      (hammingDist (p (x i)) (p (x j)) + mismatch (fun a => parity p (x a)) i j) := by
    rw [← natDist_eq_sub_of_le ((split_mono hT k) hij).le]
    apply parity_slack
    exact hp _ _ (by simp only [split_div hT]; exact hij.ne)
  rw [← pairs_const, Nat.mul_succ]
  refine (pairs_le m w h).trans ?_
  rw [pairs_add, pairs_add]
  exact Nat.add_le_add_left (Nat.add_le_add (plotkin w hs (fun i => p (x i)))
    (cut_bound w hs (fun i => parity p (x i)))) _


def spanCoeff (k i j : ℕ) : ℕ := j-i-mismatch (fun a => decide (a < k)) i j

theorem split_gap (hT : 0 < T) (k : ℕ) {i j : ℕ} (h : i < j) :
    splitPoint T k j - splitPoint T k i =
      spanCoeff k i j * T + mismatch (fun a => decide (a < k)) i j := by
  have := Nat.mul_le_mul_left T (show i+1 ≤ j from h)
  rw [Nat.mul_succ] at this
  unfold splitPoint spanCoeff mismatch
  rw [mul_comm _ T, Nat.mul_sub, Nat.mul_sub]
  by_cases hi : i < k <;> by_cases hj : j < k <;> simp [hi,hj] <;> omega

theorem split_cost (hT : 0 < T) (m k : ℕ) (w : ℕ → ℕ) :
    pairs m w (fun i j => splitPoint T k j - splitPoint T k i) =
      pairs m w (spanCoeff k) * T + pairs m w (mismatch fun a => decide (a < k)) := by
  have he : pairs m w (fun i j => splitPoint T k j - splitPoint T k i) =
      pairs m w (fun i j => spanCoeff k i j * T + mismatch (fun a => decide (a < k)) i j) := by
    refine sum_congr rfl fun j _ => sum_congr rfl fun i hi => ?_
    dsimp
    rw [split_gap hT k (mem_range.mp hi)]
  rw [he, pairs_add]
  simp only [pairs, sum_mul, mul_assoc]

theorem uniform_pairs (k : ℕ) :
    pairs (2*k+1) (fun _ => 1) (fun _ _ => 1) = k*(2*k+1) := by
  have hp := pair_weight (2*k+1) (fun _ => 1)
  simp only [one_pow, sum_const, card_range, smul_eq_mul, mul_one] at hp
  nlinarith

theorem uniform_cross (k : ℕ) :
    pairs (2*k+1) (fun _ => 1) (mismatch fun a => decide (a < k)) = k*(k+1) := by
  let b (a : ℕ) := decide (a < k)
  have hh : groupWt (2*k+1) (fun _ => 1) b true = k := by
    have he : (range (2*k+1)).filter (fun a => b a = true) = range k := by
      ext i
      simp [b]
      omega
    unfold groupWt
    rw [← card_filter, he, card_range]
  have ht : groupWt (2*k+1) (fun _ => 1) b true +
      groupWt (2*k+1) (fun _ => 1) b false = 2*k+1 := by
    unfold groupWt
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ range (2*k+1), (1 : ℕ) := by
        refine sum_congr rfl fun i _ => ?_
        cases b i <;> simp
      _ = _ := by simp
  rw [cut_eq, hh, show groupWt (2*k+1) (fun _ => 1) b false = k+1 by omega]

theorem lag_sum (m : ℕ) :
    6 * pairs m (fun _ => 1) (fun i j => j-i) + m = m^3 := by
  have inner (j : ℕ) : 2*(∑ i ∈ range j, (j-i)) = j*(j+1) := by
    have h : (∑ i ∈ range j, (j-i)) + (∑ i ∈ range j, i) = j*j := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _ ∈ range j, j := sum_congr rfl fun i hi => Nat.sub_add_cancel (mem_range.mp hi).le
        _ = _ := by simp
    cases j with
    | zero => simp
    | succ j =>
      have := sum_range_id_mul_two (j+1)
      rw [Nat.add_sub_cancel] at this
      nlinarith
  simp only [pairs, one_mul]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    nlinarith [inner m]

theorem uniform_span (hk : 0 < k) :
    3 * pairs (2*k+1) (fun _ => 1) (spanCoeff k) = k*(k+1)*(4*k-1) := by
  have he : pairs (2*k+1) (fun _ => 1) (fun i j => j-i) =
      pairs (2*k+1) (fun _ => 1) (spanCoeff k) + k*(k+1) := by
    rw [← uniform_cross, ← pairs_add]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    unfold spanCoeff mismatch
    dsimp
    split <;> omega
  have hh := lag_sum (2*k+1)
  rw [he] at hh
  have hm : 4*k-1+1 = 4*k := by omega
  have := congrArg (fun n => k*(k+1)*n) hm
  nlinarith

/-- Theorem 5(a), finite part. The integer inequality is equivalent to the
printed ceiling. The upper restriction on (2k−1)T is unnecessary. -/
theorem mantel (hT : 0 < T) (t : ℕ) (hk : 0 < k) :
    6*(2*k+1)*t+6*k ≤ 3*(k+1)*Limit T t+(k+1)*(4*k-1)*T := by
  have h := odd_cut (M := k) hT t (2*k+1) k (fun _ => 1) (by simp)
  rw [uniform_pairs, split_cost hT, uniform_cross] at h
  have hh := Nat.mul_le_mul_left 3 h
  have hx := congrArg (fun z => z*T) (uniform_span hk)
  apply Nat.le_of_mul_le_mul_left _ hk
  linarith only [hh,hx]


def fifteen (i : ℕ) : ℕ := ([1,2,3,4,4,5,5,5,5,5,4,4,3,2,1] : List ℕ)[i]?.getD 0

theorem fifteen_data :
    (∑ i ∈ range 15, fifteen i) = 53 ∧ pairs 15 fifteen (fun _ _ => 1) = 1296 ∧
    pairs 15 fifteen (spanCoeff 7) = 4908 ∧
    pairs 15 fifteen (mismatch fun a => decide (a < 7)) = 696 := by
  decide +kernel

theorem fifteen_bound (hT : 0 < T) (t : ℕ) :
    432*t+199 ≤ 117*Limit T t+818*T := by
  obtain ⟨hs,hw,hg,hc⟩ := fifteen_data
  have hh := odd_cut (M := 26) hT t 15 7 fifteen hs
  rw [split_cost hT, hw, hg, hc] at hh
  omega

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
end
