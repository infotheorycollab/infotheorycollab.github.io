import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Limits

/-!
# Time-shifted coupled de Bruijn compression, Lemma 3

The two history registers are natural numbers with their newest bit in the
least significant position. We evaluate the graph at time H. The shifted
input uses the start-of-bin bit at H+K, so the entire edge is observable
in one window of a larger horizon. Stationarity cancels the potentials.
-/

noncomputable section
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Shift
open InfoTheory.PaperProofs.SymbolPairFCC Finset

variable {B H N : ℕ} {s : Phase} {m : Flow N} {L : Atoms} {α : ℝ}
def delta (a b : Bool) : ℝ := if a=b then 0 else 1

def K (H : ℕ) := (H+1)/2
def bv (H : ℕ) := H-K H
def bu (H : ℕ) := K H-1
def roll (B w : ℕ) (a : Bool) := (2*w+bit a)%2^B
def cross (H v u : ℕ) (a b : Bool) (j : ℕ) :=
  if j < K H then delta a (u.testBit (K H-j-1)) else
    if j = K H then delta a b else delta b (v.testBit (j-K H-1))
def reward (H : ℕ) (x y z : ℕ → ℝ) (v u : ℕ) (a b : Bool) :=
  ∑ j ∈ Icc 1 H, (x j*delta b (u.testBit (j-1)) +
    y j*delta a (v.testBit (j-1)) + z j*cross H v u a b j)
def Valid (H : ℕ) (x y z : ℕ → ℝ) (P : ℕ → ℕ → ℝ) :=
  ∀ v < 2^(bv H), ∀ u < 2^(bu H), ∀ a b,
    reward H x y z v u a b + P (roll (bv H) v a) (roll (bu H) u b) ≤ 1+P v u

def pack : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => 2 * pack n (fun i => f (i+1)) + bit (f 0)

theorem pack_lt (B : ℕ) (f : ℕ → Bool) : pack B f < 2^B := by
  induction B generalizing f with
  | zero => simp [pack]
  | succ B ih =>
    rw [pack,pow_succ]
    specialize ih (fun i => f (i+1))
    cases f 0 <;> simp only [bit] <;> omega

theorem low (m : ℕ) (a : Bool) : (2*m+bit a).testBit 0 = a := by
  cases a <;> simp [bit]

theorem high (m i : ℕ) (a : Bool) : (2*m+bit a).testBit (i+1) = m.testBit i := by
  rw [Nat.testBit_add_one,Nat.mul_add_div (by decide : 0 < 2)]
  cases a <;> simp [bit]

theorem at_pack (f : ℕ → Bool) {i : ℕ} (h : i < B) : (pack B f).testBit i = f i := by
  induction B generalizing i f with
  | zero => omega
  | succ B ih =>
    rw [pack]
    cases i with
    | zero => exact low _ _
    | succ i =>
      rw [high]
      exact ih (fun i => f (i+1)) (by omega)

theorem pack_ext {f g : ℕ → Bool} (h : ∀ i < B, f i = g i) : pack B f = pack B g := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < B
  · rw [at_pack f hi,at_pack g hi,h i hi]
  · have hx (f : ℕ → Bool) := Nat.testBit_lt_two_pow
      ((pack_lt B f).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hi)))
    rw [hx,hx]

theorem roll_pack (B : ℕ) (f g : ℕ → Bool) (a : Bool) (h0 : g 0 = a)
    (h : ∀ i < B, g (i+1) = f i) : roll B (pack B f) a = pack B g := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold roll
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < B
  · simp only [hi,decide_true,Bool.true_and,at_pack g hi]
    cases i with
    | zero => rw [low,h0]
    | succ i => rw [high, at_pack f (by omega : i < B), h i (by omega)]
  · have hx := Nat.testBit_lt_two_pow
      ((pack_lt B g).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hi)))
    simp [hi,hx]

def fstAt (s : Phase) (i : ℕ) (a : Bool) := (s i a).1
def memAt (B T : ℕ) (a : Bool) (s : Phase) := pack B (fun i => fstAt s (T-1-i) a)
def vreg (H : ℕ) (s : Phase) := memAt (bv H) H true s
def ureg (H : ℕ) (s : Phase) := memAt (bu H) (H+K H) false s
def va (H : ℕ) (s : Phase) := fstAt s H true
def ua (H : ℕ) (s : Phase) := fstAt s (H+K H) false
def shift (s : Phase) (n : ℕ) : Phase := fun i => s (n+i)

theorem mem_next (s : Phase) (a : Bool) {T : ℕ} (ht : B < T) :
    roll B (memAt B T a s) (fstAt s T a) = memAt B T a (shift s 1) := by
  apply roll_pack
  · simp only [fstAt, shift,show 1+(T-1-0) = T by omega]
  · intro i hi
    simp only [fstAt,shift,show 1+(T-1-(i+1)) = T-1-i by omega]

theorem params (hH : 2 ≤ H) : 0 < K H ∧ bu H ≤ bv H ∧ bv H < H ∧ bu H < H+K H := by
  unfold bv bu K
  omega

theorem pay_sum {ι : Type} (S : Finset ι) (L : Atoms) (f : ι → Phase → ℝ) :
    payout L (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, payout L (f i) := by
  induction L with
  | nil => simp [payout]
  | cons p L ih =>
    simp only [payout,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Finset.mul_sum,sum_add_distrib]

theorem pay_add (L : Atoms) (f g : Phase → ℝ) :
    payout L (fun s => f s + g s) = payout L f + payout L g := by
  induction L with
  | nil => simp [payout]
  | cons p L ih =>
    simp only [payout,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem pay_mul (L : Atoms) (a : ℝ) (f : Phase → ℝ) :
    payout L (fun s => a*f s) = a*payout L f := by
  induction L with
  | nil => simp [payout]
  | cons p L ih =>
    simp only [payout,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem pay_le (hl : ∀ p ∈ L, 0 ≤ p.2) {f g : Phase → ℝ} (h : ∀ p ∈ L, f p.1 ≤ g p.1) :
    payout L f ≤ payout L g := by
  induction L with
  | nil => simp [payout]
  | cons p L ih =>
    simp only [payout,List.map_cons,List.sum_cons] at ih ⊢
    exact add_le_add (mul_le_mul_of_nonneg_left (h p (by simp)) (hl p (by simp)))
      (ih (fun p hp => hl _ (List.mem_cons_of_mem _ hp)) (fun p hp => h _ (List.mem_cons_of_mem _ hp)))

theorem shift_pay (hl : Realizes L m) (f : Phase → ℝ)
    (he : ∀ s s' : Phase, (∀ i ≤ N, s i = s' i) → f s = f s') :
    payout L (fun s => f (shift s 1)) = payout L f := by
  let g : Windows N → ℝ := fun w => f (fun i => w ⟨min i N,by omega⟩)
  have h (n : ℕ) : payout L (fun s => f (shift s n)) = value m g := by
    rw [← hl.2 n]
    congr 1
    funext s
    apply he
    intro i hi
    simp [shift,window,Nat.min_eq_left hi]
  have hz (s : Phase) : shift s 0 = s := by funext i; simp [shift]
  simpa only [hz] using (h 1).trans (h 0).symm

def potential (P : ℕ → ℕ → ℝ) (H : ℕ) (s : Phase) := P (vreg H s) (ureg H s)

theorem shift_potential (hl : Realizes L m) (hN : H+K H ≤ N) (P : ℕ → ℕ → ℝ) :
    payout L (fun s => potential P H (shift s 1)) = payout L (potential P H) := by
  apply shift_pay hl
  intro s s' he
  unfold potential vreg ureg memAt
  congr 1 <;> apply pack_ext <;> intro i hi <;> unfold fstAt <;> rw [he _ (by omega)]


theorem delta_lower (hl : Realizes L m) (hm : Restricted .full α m) (hs : Supported m L)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ N) (i : ℕ) (a b : Bool) :
    2-α*lag j a b ≤ payout L (fun s => delta (fstAt s i a) (fstAt s (i+j) b)) := by
  apply (hm.1.2 j hj hj' a b).trans
  rw [← hl.2 i]
  apply pay_le hl.1
  intro p hp
  have hx (k : ℕ) (c : Bool) : (p.1 k c).2 = false := by
    have h : Allowed .full (window p.1 k N) := by
      by_contra h
      exact ((hs p hp).1 k).ne' (hm.2.1 _ h)
    exact h.1 0 c
  have he : p.1 i a = p.1 (i+j) b ↔ (p.1 i a).1 = (p.1 (i+j) b).1 :=
    ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h ((hx _ _).trans (hx _ _).symm)⟩
  simp only [point,disagreement,window,delta,fstAt,Fin.val_zero,add_zero,
    Nat.min_eq_left hj',he]
  exact le_rfl

theorem lag_score (hl : Realizes L m) (hm : Restricted .full α m) (hs : Supported m L)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ N) {T : ℕ} (ht : B < T)
    (a : Bool) (x : ℝ) (hx : 0 ≤ x) (hzero : B < j → x = 0) :
    x*(2-j*α) ≤ payout L (fun s => x * delta (fstAt s T a) ((memAt B T a s).testBit (j-1))) := by
  rw [pay_mul]
  by_cases h : B < j
  · simp [hzero h]
  have he (s : Phase) : (memAt B T a s).testBit (j-1) = fstAt s (T-j) a := by
    unfold memAt
    rw [at_pack _ (by omega : j-1 < B)]
    simp [show T-1-(j-1) = T-j by omega]
  have he' (a b : Bool) : delta a b = delta b a := by simp [delta,eq_comm]
  have h0 := delta_lower hl hm hs hj hj' (T-j) a a
  rw [show T-j+j = T by omega,lag,add_sub_cancel_right,mul_comm] at h0
  simp only [he]
  apply mul_le_mul_of_nonneg_left _ hx
  conv_rhs => arg 2; ext s; rw [he']
  exact h0

theorem cross_score (hl : Realizes L m) (hm : Restricted .full α m) (hs : Supported m L)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ H) (hN : H ≤ N) :
    2-j*α+α ≤ payout L (fun s => cross H (vreg H s) (ureg H s) (va H s) (ua H s) j) := by
  have haux (i : ℕ) : 2-j*α+α ≤ payout L (fun s =>
      delta (fstAt s i true) (fstAt s (i+j) false)) := by
    have hh := delta_lower hl hm hs hj (hj'.trans hN) i true false
    simp only [lag,bit,Nat.cast_zero,Nat.cast_one] at hh
    linarith
  rcases lt_trichotomy j (K H) with h|h|h
  · have he (s : Phase) :
        (ureg H s).testBit (K H-j-1) = fstAt s (H+j) false := by
      unfold ureg memAt
      rw [at_pack _ (by unfold bu; omega : K H-j-1 < bu H)]
      rw [show H+K H-1-(K H-j-1) = H+j by omega]
    simpa only [cross,ite_eq_left h,he,va] using haux H
  · subst j
    simpa only [cross,lt_self_iff_false,ite_false,ite_true,va,ua] using haux H
  · have he (s : Phase) :
        (vreg H s).testBit (j-K H-1) = fstAt s (H+K H-j) true := by
      unfold vreg memAt
      rw [at_pack _ (by unfold bv; omega : j-K H-1 < bv H)]
      rw [show H-1-(j-K H-1) = H+K H-j by omega]
    have hh := haux (H+K H-j)
    rw [show H+K H-j+j = H+K H by omega] at hh
    simp only [cross,ite_eq_right (not_lt.mpr h.le),ite_eq_right h.ne',he,ua]
    have he' (a b : Bool) : delta a b = delta b a := by simp [delta,eq_comm]
    conv_rhs => arg 2; ext s; rw [he']
    exact hh

theorem per_lag (hl : Realizes L m) (hm : Restricted .full α m) (hs : Supported m L)
    (hH : 2 ≤ H) (hN : H ≤ N) {j : ℕ} (hj : j ∈ Icc 1 H)
    (x y z : ℝ) (hn : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) (hz : bu H < j → x = 0 ∧ y = 0) :
    (x+y+z)*(2-j*α)+α*z ≤ payout L (fun s =>
      x*delta (ua H s) ((ureg H s).testBit (j-1)) +
      y*delta (va H s) ((vreg H s).testBit (j-1)) +
      z*cross H (vreg H s) (ureg H s) (va H s) (ua H s) j) := by
  obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
  obtain ⟨_,hu,hv,hu'⟩ := params hH
  have hx := lag_score hl hm hs hj (hj'.trans hN) hu' false x hn.1 (fun h => (hz h).1)
  have hy := lag_score hl hm hs hj (hj'.trans hN) hv true y hn.2.1 (fun h => (hz (hu.trans_lt h)).2)
  have hxy := add_le_add (add_le_add hx hy)
    (mul_le_mul_of_nonneg_left (cross_score hl hm hs hj hj' hN) hn.2.2)
  rw [pay_add,pay_add,pay_mul L z]
  unfold va ua vreg ureg
  exact le_trans (by apply le_of_eq; ring) hxy

theorem shifted (hH : 2 ≤ H) (ha : 0 < α) {x y z : ℕ → ℝ}
    (hn : ∀ j ∈ Icc 1 H, 0 ≤ x j ∧ 0 ≤ y j ∧ 0 ≤ z j)
    (hs : ∀ j ∈ Icc 1 H, bu H < j → x j = 0 ∧ y j = 0)
    (P : ℕ → ℕ → ℝ) (hp : Valid H x y z P) :
    (∑ j ∈ Icc 1 H, ((x j+y j+z j)*(2-j*α)+α*z j)) ≤ curve .full α := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2/α)
  let N := max M (H+K H)
  have hn' : 2/α < N := hM.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  have hN : H+K H ≤ N := le_max_right _ _
  obtain ⟨m,hm,he⟩ := cost_attained .full N ha.le
  obtain ⟨_,hl⟩ := uniformly_realized N
  obtain ⟨L,hL,_,hs'⟩ := hl m hm.1.1
  let f (s : Phase) := reward H x y z (vreg H s) (ureg H s) (va H s) (ua H s)
  have hf : payout L f + payout L (fun s => potential P H (shift s 1)) ≤
      payout L (fun _ => 1) + payout L (potential P H) := by
    rw [← pay_add,← pay_add]
    apply pay_le hL.1
    intro p _
    obtain ⟨_,_,hv,hu⟩ := params hH
    have hh := hp (vreg H p.1) (pack_lt _ _) (ureg H p.1) (pack_lt _ _) (va H p.1) (ua H p.1)
    unfold f potential vreg ureg va ua
    rw [← mem_next p.1 true hv,← mem_next p.1 false hu]
    exact hh
  rw [shift_potential hL hN] at hf
  have hmass : payout L (fun _ => 1) = curve .full α := by
    rw [curve_eq .full ha hn',← he]
    exact hL.2 0 (fun _ => 1)
  rw [← hmass]
  apply le_trans _ (le_of_add_le_add_right hf)
  unfold f reward
  rw [pay_sum]
  exact sum_le_sum fun j hj => per_lag hL hm hs' hH (by omega) hj _ _ _ (hn j hj) (hs j hj)

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Shift
end
