import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Transfer
import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.RootRate

/-! Reachable rival class within the prescribed finite box. States have a
zero placeholder at the tagged coordinate. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
open Set Real Filter Topology Finset Box
variable {N : ℕ} {Ω : Type*} {x y p : ℝ}
variable (P : Stationary (State N) Ω) (i : Fin N) (L : ℕ)

lemma size_zero (N : ℕ) : size (0 : State N) = 0 := by simp [size]
lemma zero_of_size {q : State N} (h : size q = 0) : q = 0 := by
  funext j
  have := size_rival q j
  exact show q j = 0 by omega

namespace Capture

def move (q : State N) (o : Ω) := rival (P.next (pin q i) o) i
def edge (q r : State N) := size r ≤ L ∧ ∃ o, 0 < P.prob (pin q i) o ∧ move P i q o = r
def Reach := Relation.ReflTransGen (edge P i L) 0
abbrev Node := {q : State N // Reach P i L q}
def origin : Node P i L := ⟨0,Relation.ReflTransGen.refl⟩
instance : Nonempty (Node P i L) := ⟨origin P i L⟩
lemma node_info (q : State N) (h : Reach P i L q) : size q ≤ L ∧ q i = 0 := by
  induction h with
  | refl => simp [size_zero]
  | tail _ e =>
    obtain ⟨hh,o,_,rfl⟩ := e
    exact ⟨hh,by simp [move,rival]⟩
instance : Fintype (Node P i L) :=
  ((finite_ball N L).subset (t := {q | Reach P i L q})
    (fun q h => (node_info P i L q h).1)).fintype

open Classical in
def node (q : State N) : Option (Node P i L) := if h : Reach P i L q then some ⟨q,h⟩ else none

lemma node_eq (r : Node P i L) : node P i L r.val = some r := by
  simp [node,r.property]
lemma node_iff (q : State N) (r : Node P i L) : node P i L q = some r ↔ q = r.val := by
  constructor
  · unfold node;split
    · intro h
      exact congrArg Subtype.val (Option.some.inj h)
    simp
  rintro rfl
  exact node_eq P i L r

def box : Killed (Node P i L) Ω where
  p r := P.prob (pin r.val i)
  nn _ := P.pos _
  total _ := P.row _
  next r o := node P i L (move P i r.val o)
  inc r o := (P.next (pin r.val i) o i:ℤ)-1

lemma to_node {q : Node P i L} (o : Ω) (ho : 0 < P.prob (pin q.val i) o)
    (h : size (move P i q.val o) ≤ L) : ∃ r, (box P i L).edge q r ∧ r.val = move P i q.val o := by
  let r : Node P i L := ⟨_,Relation.ReflTransGen.tail q.property ⟨h,o,ho,rfl⟩⟩
  exact ⟨r,⟨o,ho,node_eq P i L r⟩,rfl⟩

lemma outward (r : Node P i L) :
    Relation.ReflTransGen (box P i L).edge (origin P i L) r := by
  rcases r with ⟨q,h⟩
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b ha e ih =>
    obtain ⟨hb,o,ho,he⟩ := e
    exact Relation.ReflTransGen.tail ih ⟨o,ho,(node_iff P i L _ ⟨b,ha.tail ⟨hb,o,ho,he⟩⟩).mpr he⟩


lemma pin_rival (q : State N) (hi : q i = 0) : rival (pin q i) i = q := by
  funext j
  by_cases hj : j = i
  · simp [hj,rival,hi]
  simp [rival,pin,hj]

variable {P} {A : ArrivalLaw} {μ : ℕ → ℝ} (C : Capture P A μ)
lemma drain (hs : C.Slot) (q : State N) (j : Fin N) (hj : 0 < q j) :
    ∃ o, 0 < P.prob q o ∧ size (P.next q o)+1 = size q ∧
    P.next q o j + 1 = q j ∧ ∀ k, k ≠ j → P.next q o k = q k := by
  obtain ⟨o,ho,ha,hd⟩ := hs.serve q j hj
  have hr : size (rival (C.dep q o) j) = 0 := by
    have := C.single q o
    have := size_rival (C.dep q o) j
    omega
  have he : size (rival (C.arr o) j) = 0 := by simp [size,rival,funext ha]
  have hx := C.update q o j
  rw [ha,hd,add_zero] at hx
  refine ⟨o,ho,?_,hx,?_⟩
  · have := C.update_rival q o j
    have := size_rival (P.next q o) j
    have := size_rival q j
    omega
  intro k hk
  have h : C.dep q o k = 0 := by
    simpa [rival,hk] using congrFun (zero_of_size hr) k
  simpa [ha,h] using C.update q o k

lemma loops (hs : C.Slot) : (box P i L).loops := by
  intro q
  obtain ⟨o,ho,_,hj,he⟩ := C.drain hs (pin q.val i) i (by simp [pin])
  have hi := (node_info P i L q.val q.property).2
  refine ⟨o,ho,(node_iff P i L _ q).mpr ?_,?_⟩
  · funext k
    by_cases hk : k = i
    · simp [move,rival,hk,hi]
    rw [move, rival, Function.update_of_ne hk, he k hk, pin, Function.update_of_ne hk]
  change (P.next (pin q.val i) o i:ℤ)-1 = -1
  have h : pin q.val i i = 1 := by simp [pin]
  omega

lemma paths (hs : C.Slot) : (box P i L).paths := by
  suffices hh : ∀ n, ∀ q : Node P i L, size q.val ≤ n →
      Relation.ReflTransGen (box P i L).edge q (origin P i L) from
    fun q r => (hh _ q le_rfl).trans (outward P i L r)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hq
    by_cases hz : q.val = 0
    · rw [show q = origin P i L from Subtype.ext hz]
    obtain ⟨j,hj⟩ : ∃ j, 0 < q.val j := by
      by_contra! he
      exact hz (funext fun j => Nat.eq_zero_of_le_zero (he j))
    obtain ⟨hl,hi⟩ := node_info P i L q.val q.property
    have hn : j ≠ i := by rintro rfl;omega
    have hpin : pin q.val i i = 1 := by simp [pin]
    obtain ⟨o,ho,hsz,_,he⟩ := C.drain hs (pin q.val i) j (by simpa [pin,hn])
    have hd : size (move P i q.val o) < size q.val := by
      have ht := size_rival (pin q.val i) i
      rw [pin_rival i _ hi] at ht
      have := size_rival (P.next (pin q.val i) o) i
      have := he i hn.symm
      unfold move
      omega
    obtain ⟨r,hr,hr'⟩ := to_node P i L (q:=q) o ho (hd.le.trans hl)
    exact (Relation.ReflTransGen.single hr).trans
      (ih _ (hd.trans_le hq) r (le_of_eq (congrArg size hr')))

lemma finiteAt (C : Capture P A μ) (hx : 0 < x) (hxR : (↑x : WithTop ℝ) < A.radius) :
    (box P i L).FiniteAt x := by
  intro r
  have htot := (C.total (pin r.val i) i x 1 hx hxR zero_le_one A.one_lt_radius).summable
  refine Summable.of_nonneg_of_le (fun o => mul_nonneg (P.pos _ o) (zpow_pos hx _).le)
    (fun o => ?_) (htot.mul_right (max 1 x⁻¹))
  have hpin : pin r.val i i = 1 := by simp [pin]
  have hupd := C.update (pin r.val i) o i
  have hdep : C.dep (pin r.val i) o i ≤ 1 :=
    (size_rival (C.dep (pin r.val i) o) i).trans_le (C.single _ o) |> fun h => by omega
  have hinc : (P.next (pin r.val i) o i : ℤ) - 1 = (C.arr o i : ℤ) - (C.dep (pin r.val i) o i : ℤ) := by
    omega
  change P.prob (pin r.val i) o * x ^ ((P.next (pin r.val i) o i : ℤ) - 1) ≤
    P.prob (pin r.val i) o * arriveTilt (C.arr o) i x 1 * max 1 x⁻¹
  rw [hinc, arriveTilt, one_pow, mul_one, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (P.pos _ o)
  have hdep_cases : C.dep (pin r.val i) o i = 0 ∨ C.dep (pin r.val i) o i = 1 := by omega
  rcases hdep_cases with hd | hd
  · rw [hd, Nat.cast_zero, sub_zero, zpow_natCast]
    exact le_mul_of_one_le_right (pow_pos hx _).le (le_max_left _ _)
  · rw [hd, Nat.cast_one, zpow_sub₀ hx.ne', zpow_natCast, zpow_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_pos hx _).le

lemma exit (hs : C.Slot) (hN : 2 ≤ N) : (box P i L).exit := by
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image (Finset.univ : Finset (Node P i L))
    (fun q => size q.val) Finset.univ_nonempty
  obtain ⟨o, ho, ha, hd⟩ := hs.grow
  have hcard : 1 < Fintype.card (Fin N) := by rw [Fintype.card_fin]; omega
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hcard i
  refine ⟨r, o, ?_, ?_⟩
  · change 0 < P.prob (pin r.val i) o
    rw [hs.common]; exact ho
  change node P i L (move P i r.val o) = none
  have hgt : size r.val < size (move P i r.val o) := by
    have hupd := C.update_rival (pin r.val i) o i
    have hpr := pin_rival i r.val (node_info P i L r.val r.property).2
    have hdep0 : size (rival (C.dep (pin r.val i) o) i) = 0 := by
      simp only [size, rival]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = i <;> simp [hk, hd]
    have harr : 0 < size (rival (C.arr o) i) := by
      have h1 : rival (C.arr o) i j ≤ size (rival (C.arr o) i) :=
        Finset.single_le_sum (f := rival (C.arr o) i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2 : rival (C.arr o) i j = C.arr o j := by simp [rival, hj]
      have := ha j
      omega
    unfold move
    rw [hpr, hdep0] at hupd
    omega
  unfold node
  split_ifs with hreach
  · exfalso
    have hle : size (move P i r.val o) ≤ size r.val :=
      hr ⟨move P i r.val o, hreach⟩ (Finset.mem_univ _)
    omega
  · rfl

lemma stay_ge (C : Capture P A μ) (hx : 1 ≤ x) (hxR : (↑x : WithTop ℝ) < A.radius) (r : Node P i L) :
    A.mgf x * A.p0 ^ (N - 1) * (1 - μ (active (pin r.val i) - 1) * (1 - x⁻¹)) ≤
      (box P i L).T x 1 r := by
  have hx' := zero_lt_one.trans_le hx
  have hz : (↑(0 : ℝ) : WithTop ℝ) < A.radius :=
    lt_trans (WithTop.coe_lt_coe.mpr zero_lt_one) A.one_lt_radius
  set q := pin r.val i
  have hqi : 0 < q i := by simp [q, pin]
  have htot := C.total q i x 0 hx' hxR le_rfl hz
  have htag := C.tagged q i x 0 hx' hxR le_rfl hz
  have hsub := htot.sub (htag.mul_right (1 - x⁻¹))
  have hrhs : arrPGF A N x 0 - arrPGF A N x 0 * (if 0 < q i then μ (active q - 1) else 0) * (1 - x⁻¹) =
      A.mgf x * A.p0 ^ (N - 1) * (1 - μ (active q - 1) * (1 - x⁻¹)) := by
    simp [arrPGF, pgf_zero, hqi]; ring
  rw [hrhs] at hsub
  refine hasSum_le (fun o => ?_) hsub ((box P i L).sum hx' (C.finiteAt i L hx' hxR) 1 r)
  change P.prob q o * arriveTilt (C.arr o) i x 0 -
      P.prob q o * arriveTilt (C.arr o) i x 0 * (C.dep q o i : ℝ) * (1 - x⁻¹) ≤
    P.prob q o * x ^ ((P.next q o i : ℤ) - 1) * ext 1 ((box P i L).next r o)
  by_cases ha : size (rival (C.arr o) i) = 0
  · by_cases hp : P.prob q o = 0
    · simp [hp]
    have hpos : 0 < P.prob q o := lt_of_le_of_ne (P.pos q o) (Ne.symm hp)
    have hsz : size (move P i r.val o) ≤ L := by
      have hupd := C.update_rival q o i
      have hpr := pin_rival i r.val (node_info P i L r.val r.property).2
      have hrl := (node_info P i L r.val r.property).1
      change size (rival (P.next q o) i) ≤ L
      rw [show rival q i = r.val from hpr, ha] at hupd
      omega
    have hreach : Reach P i L (move P i r.val o) :=
      Relation.ReflTransGen.tail r.property ⟨hsz, o, hpos, rfl⟩
    have hnext : (box P i L).next r o = some ⟨move P i r.val o, hreach⟩ := by
      simp [box, node, hreach]
    rw [hnext, Box.ext, Pi.one_apply, mul_one, arriveTilt, ha, pow_zero, mul_one]
    have hpin : q i = 1 := by simp [q, pin]
    have hupd := C.update q o i
    have hdep : C.dep q o i ≤ 1 :=
      (size_rival (C.dep q o) i).trans_le (C.single q o) |> fun h => by omega
    have hinc : (P.next q o i : ℤ) - 1 = (C.arr o i : ℤ) - (C.dep q o i : ℤ) := by omega
    rw [hinc]
    have hdep_cases : C.dep q o i = 0 ∨ C.dep q o i = 1 := by omega
    rcases hdep_cases with hd | hd
    · rw [hd]; norm_num
    · rw [hd]; push_cast
      rw [zpow_sub₀ hx'.ne', zpow_natCast, zpow_one, div_eq_mul_inv]
      ring_nf; exact le_rfl
  · rw [arriveTilt, zero_pow ha, mul_zero, mul_zero, zero_mul, zero_mul, sub_zero]
    have hext : 0 ≤ Box.ext (1 : Node P i L → ℝ) ((box P i L).next r o) := by
      cases (box P i L).next r o <;> simp [Box.ext]
    exact mul_nonneg (mul_nonneg (P.pos q o) (zpow_pos hx' _).le) hext

lemma exists_large_box (C : Capture P A μ) (hsteep : A.IsSteep) (hp0 : 0 < A.p0) {c : ℝ} (hc : 0 < c)
    (hμ0 : ∀ m, 0 ≤ μ m) (hμ1 : ∀ m, μ m ≤ 1 - c) :
    ∃ b : ℝ, 1 < b ∧ (↑b : WithTop ℝ) < A.radius ∧ (1 : Node P i L → ℝ) ≤ (box P i L).T b 1 := by
  have hc' : 0 < A.p0 ^ (N - 1) * c := mul_pos (pow_pos hp0 _) hc
  have hlarge : ∃ b : ℝ, 1 < b ∧ (↑b : WithTop ℝ) < A.radius ∧ (A.p0 ^ (N - 1) * c)⁻¹ ≤ A.mgf b := by
    cases hR : A.radius with
    | top =>
      simp only [ArrivalLaw.IsSteep, hR] at hsteep
      have h1 : ∀ᶠ b in atTop, (A.p0 ^ (N - 1) * c)⁻¹ ≤ A.mgf b :=
        hsteep.eventually (eventually_ge_atTop _)
      have h2 : ∀ᶠ b : ℝ in atTop, 1 < b := eventually_gt_atTop 1
      obtain ⟨b, hb1, hb2⟩ := (h2.and h1).exists
      exact ⟨b, hb1, WithTop.coe_lt_top b, hb2⟩
    | coe r =>
      have hr : 1 < r := by
        have := A.one_lt_radius
        rw [hR] at this
        exact WithTop.coe_lt_coe.mp this
      simp only [ArrivalLaw.IsSteep, hR] at hsteep
      have h1 : ∀ᶠ b in 𝓝[<] r, (A.p0 ^ (N - 1) * c)⁻¹ ≤ A.mgf b :=
        hsteep.eventually (eventually_ge_atTop _)
      have h2 : ∀ᶠ b in 𝓝[<] r, 1 < b ∧ b < r := Ioo_mem_nhdsLT hr
      have : (𝓝[<] r).NeBot := nhdsLT_neBot r
      obtain ⟨b, ⟨hb1, hbr⟩, hb2⟩ := (h2.and h1).exists
      exact ⟨b, hb1, WithTop.coe_lt_coe.mpr hbr, hb2⟩
  obtain ⟨b, hb1, hbR, hmgf⟩ := hlarge
  refine ⟨b, hb1, hbR, fun r => ?_⟩
  have hst := C.stay_ge i L hb1.le hbR r
  have hfac : c ≤ 1 - μ (active (pin r.val i) - 1) * (1 - b⁻¹) := by
    have h1 : 1 - b⁻¹ ≤ 1 := by linarith [inv_pos.mpr (one_pos.trans hb1)]
    have h2 : μ (active (pin r.val i) - 1) * (1 - b⁻¹) ≤ μ (active (pin r.val i) - 1) :=
      mul_le_of_le_one_right (hμ0 _) h1
    linarith [hμ1 (active (pin r.val i) - 1)]
  have hmgf_pos : 0 < A.mgf b := A.mgf_pos (one_pos.trans hb1) hbR
  have h1 : 1 ≤ A.mgf b * (A.p0 ^ (N - 1) * c) := by
    calc (1 : ℝ) = (A.p0 ^ (N - 1) * c)⁻¹ * (A.p0 ^ (N - 1) * c) := (inv_mul_cancel₀ hc'.ne').symm
      _ ≤ A.mgf b * (A.p0 ^ (N - 1) * c) := mul_le_mul_of_nonneg_right hmgf hc'.le
  have h2 : A.mgf b * (A.p0 ^ (N - 1) * c) ≤
      A.mgf b * A.p0 ^ (N - 1) * (1 - μ (active (pin r.val i) - 1) * (1 - b⁻¹)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hfac (mul_nonneg hmgf_pos.le (pow_nonneg hp0.le _))
  exact h1.trans (h2.trans hst)

lemma mass_zero (hs : C.Slot) : 0 < P.mass 0 := by
  suffices h : ∀ n, ∀ q : State N, size q ≤ n → 0 < P.mass q → 0 < P.mass 0 by
    obtain ⟨q, hq⟩ := StationaryQueues.positive_site P.nonneg P.total
    exact h (size q) q le_rfl hq
  intro n
  induction n with
  | zero =>
    intro q hsz hq
    rwa [zero_of_size (Nat.le_zero.mp hsz)] at hq
  | succ n ih =>
    intro q hsz hq
    by_cases hz : size q = 0
    · rwa [zero_of_size hz] at hq
    obtain ⟨j, hj⟩ : ∃ j, 0 < q j := by
      by_contra! he
      have : q = 0 := funext fun j => Nat.eq_zero_of_le_zero (he j)
      exact hz (by rw [this, size_zero])
    obtain ⟨o, ho, hsz', _, _⟩ := C.drain hs q j hj
    exact ih (P.next q o) (by omega) (P.reach hq ho)

lemma grow_solo (C : Capture P A μ) (hp0 : 0 < A.p0) (hμ0 : μ 0 < 1) (q : State N) (hr : rival q i = 0) :
    ∃ o, 0 < P.prob q o ∧ q i < P.next q o i ∧ rival (P.next q o) i = 0 := by
  have hx_ex : ∃ x : ℝ, 1 < x ∧ (↑x : WithTop ℝ) < A.radius := by
    cases hR : A.radius with
    | top => exact ⟨2, one_lt_two, WithTop.coe_lt_top 2⟩
    | coe r =>
      have hr' : 1 < r := by
        have := A.one_lt_radius; rw [hR] at this; exact WithTop.coe_lt_coe.mp this
      exact ⟨(1 + r) / 2, by linarith, WithTop.coe_lt_coe.mpr (by linarith)⟩
  obtain ⟨x, hx1, hxR⟩ := hx_ex
  have hx' := one_pos.trans hx1
  have hz : (↑(0 : ℝ) : WithTop ℝ) < A.radius :=
    lt_trans (WithTop.coe_lt_coe.mpr zero_lt_one) A.one_lt_radius
  have h1 := (C.total q i x 0 hx' hxR le_rfl hz).sub (C.tagged q i x 0 hx' hxR le_rfl hz)
  have h2 := (C.total q i 1 0 one_pos A.one_lt_radius le_rfl hz).sub
    (C.tagged q i 1 0 one_pos A.one_lt_radius le_rfl hz)
  have hdiff := h1.sub h2
  have hact : 0 < q i → active q - 1 = 0 := by
    intro hqi
    have hq_eq : ∀ j, j ≠ i → q j = 0 := by
      intro j hj
      have := congrFun hr j
      simpa [rival, hj] using this
    have : active q = 1 := by
      unfold active
      rw [Finset.card_eq_one]
      refine ⟨i, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj; by_contra hne; have := hq_eq j hne; omega
      · rintro rfl; exact hqi
    omega
  have hsum_pos : 0 < (arrPGF A N x 0 - arrPGF A N x 0 * (if 0 < q i then μ (active q - 1) else 0)) -
      (arrPGF A N 1 0 - arrPGF A N 1 0 * (if 0 < q i then μ (active q - 1) else 0)) := by
    have hfac : 0 < 1 - (if 0 < q i then μ (active q - 1) else 0) := by
      split_ifs with hqi
      · rw [hact hqi]; linarith
      · linarith
    have hmgf : 0 < A.mgf x - 1 := sub_pos.mpr (A.mgf_gt_one hx1 hxR)
    have hrewrite : (arrPGF A N x 0 - arrPGF A N x 0 * (if 0 < q i then μ (active q - 1) else 0)) -
        (arrPGF A N 1 0 - arrPGF A N 1 0 * (if 0 < q i then μ (active q - 1) else 0)) =
        (A.mgf x - 1) * A.p0 ^ (N - 1) * (1 - (if 0 < q i then μ (active q - 1) else 0)) := by
      split_ifs <;> simp [arrPGF, pgf_zero, A.mgf_one] <;> ring
    rw [hrewrite]
    exact mul_pos (mul_pos hmgf (pow_pos hp0 _)) hfac
  have hex : ∃ o, 0 < (P.prob q o * arriveTilt (C.arr o) i x 0 -
      P.prob q o * arriveTilt (C.arr o) i x 0 * (C.dep q o i : ℝ)) -
      (P.prob q o * arriveTilt (C.arr o) i 1 0 -
      P.prob q o * arriveTilt (C.arr o) i 1 0 * (C.dep q o i : ℝ)) := by
    by_contra! hle
    have htsum_le : ∑' o, ((P.prob q o * arriveTilt (C.arr o) i x 0 -
        P.prob q o * arriveTilt (C.arr o) i x 0 * (C.dep q o i : ℝ)) -
        (P.prob q o * arriveTilt (C.arr o) i 1 0 -
        P.prob q o * arriveTilt (C.arr o) i 1 0 * (C.dep q o i : ℝ))) ≤ 0 :=
      tsum_nonpos hle
    linarith [hdiff.tsum_eq]
  obtain ⟨o, ho⟩ := hex
  have hfact : (P.prob q o * arriveTilt (C.arr o) i x 0 -
      P.prob q o * arriveTilt (C.arr o) i x 0 * (C.dep q o i : ℝ)) -
      (P.prob q o * arriveTilt (C.arr o) i 1 0 -
      P.prob q o * arriveTilt (C.arr o) i 1 0 * (C.dep q o i : ℝ)) =
      P.prob q o * (x ^ (C.arr o i) - 1) * (0 : ℝ) ^ (size (rival (C.arr o) i)) *
        (1 - (C.dep q o i : ℝ)) := by
    simp [arriveTilt]; ring
  rw [hfact] at ho
  have hprob : 0 < P.prob q o := by
    by_contra hnp
    have : P.prob q o = 0 := le_antisymm (not_lt.mp hnp) (P.pos q o)
    simp [this] at ho
  have ha_rival : size (rival (C.arr o) i) = 0 := by
    by_contra hne
    simp [zero_pow hne] at ho
  have hdep0 : C.dep q o i = 0 := by
    have hdep_le : C.dep q o i ≤ 1 :=
      (size_rival (C.dep q o) i).trans_le (C.single q o) |> fun h => by omega
    by_contra hne
    have : C.dep q o i = 1 := by omega
    simp [this] at ho
  have ha_pos : 0 < C.arr o i := by
    by_contra hnp
    have : C.arr o i = 0 := by omega
    simp [this] at ho
  refine ⟨o, hprob, ?_, ?_⟩
  · have := C.update q o i; omega
  · have hupd := C.update_rival q o i
    rw [hr, size_zero, ha_rival] at hupd
    exact zero_of_size (by omega)

def linked (hs : C.Slot) (hp0 : 0 < A.p0) (hμ0 : μ 0 < 1) :
    (box P i L).Linked P (fun q => q i) where
  phase q := node P i L (rival q i)
  high := by
    refine ⟨origin P i L, fun n => ?_⟩
    induction n with
    | zero =>
      refine ⟨0, C.mass_zero hs, Nat.zero_le _, ?_⟩
      have : rival (0 : State N) i = 0 := by funext j; by_cases h : j = i <;> simp [rival, h]
      rw [this]
      exact node_eq P i L (origin P i L)
    | succ n ih =>
      obtain ⟨s, hms, hns, hph⟩ := ih
      have hr : rival s i = 0 := (node_iff P i L _ (origin P i L)).mp hph
      obtain ⟨o, ho, hgt, hr'⟩ := C.grow_solo i hp0 hμ0 s hr
      refine ⟨P.next s o, P.reach hms ho, by omega, ?_⟩
      rw [hr']
      exact node_eq P i L (origin P i L)
  slot s hs_pos r hr o := by
    have hsr : rival s i = r.val := (node_iff P i L _ r).mp hr
    obtain ⟨hriv, htag⟩ := C.pinned hs s i hs_pos o
    rw [hsr] at hriv htag
    refine ⟨?_, ?_, ?_⟩
    · change P.prob s o = P.prob (pin r.val i) o
      rw [hs.common s o, hs.common (pin r.val i) o]
    · change node P i L (rival (P.next s o) i) = node P i L (move P i r.val o)
      rw [hriv, move]
    · change (P.next s o i : ℤ) = ((P.next (pin r.val i) o i : ℤ) - 1) + (s i : ℤ)
      omega

theorem perron_upper (D : Capture P A (collisionMu p)) (hs : D.Slot)
    (hN : 2 ≤ N) (hp0 : 0 < p) (hp1 : p < 1) (hp0A : 0 < A.p0) (hsteep : A.IsSteep)
    (i : Fin N) (L : ℕ) :
    ∃ x : ℝ, 1 < x ∧ (↑x : WithTop ℝ) < A.radius ∧
      Box.Perron ((box P i L).T x) ∧
      (∀ y : ℝ, 1 < y → (↑y : WithTop ℝ) < A.radius → Box.Perron ((box P i L).T y) → y = x) ∧
      (∀ y : ℝ, 1 ≤ y → ∀ u, Box.Nontriv u → u ≤ (box P i L).T y u → x ≤ y) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        -((n : ℝ)⁻¹ * log (P.tail (fun q => q i) n)) ≤ log x + ε) := by
  have hμ_nn : ∀ m, 0 ≤ collisionMu p m := fun m =>
    mul_nonneg hp0.le (pow_nonneg (by linarith) m)
  have hμ_le : ∀ m, collisionMu p m ≤ 1 - (1 - p) := fun m => by
    have hpow : (1 - p) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    unfold collisionMu
    nlinarith
  obtain ⟨b, hb1, hbR, hTb⟩ := D.exists_large_box i L hsteep hp0A (by linarith : 0 < 1 - p) hμ_nn hμ_le
  have hfb := D.finiteAt i L (one_pos.trans hb1) hbR
  have hloops := D.loops i L hs
  have hpaths := D.paths i L hs
  have hexit := D.exit i L hs hN
  obtain ⟨x, hx, hperr, huniq, hcw⟩ := (box P i L).unique hb1 hfb hTb hloops hpaths hexit
  have hxR : (↑x : WithTop ℝ) < A.radius := lt_of_le_of_lt (WithTop.coe_le_coe.mpr hx.2) hbR
  obtain ⟨v, hv, hTv⟩ := hperr
  have hμ0 : collisionMu p 0 < 1 := by simp [collisionMu, hp1]
  have hup := (box P i L).upper (D.linked i L hs hp0A hμ0) hx.1
    (D.finiteAt i L (one_pos.trans hx.1) hxR) hloops hv hTv.ge
  refine ⟨x, hx.1, hxR, ⟨v, hv, hTv⟩, ?_, hcw, hup⟩
  intro y hy hyR hyP
  exact huniq y hy (D.finiteAt i L (one_pos.trans hy) hyR) hyP

end Capture
end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift
end
