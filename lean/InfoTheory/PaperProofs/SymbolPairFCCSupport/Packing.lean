module
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Segments
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

section
/-! Equally spaced shifts and an elementary substitute for prime
selection in the large blocks. All outer moduli are even. Distinct
positive crossing counts in a single comparison differ by one, and
two close moduli cannot divide the same small positive count. -/
open Finset
namespace InfoTheory.PaperProofs.SymbolPairFCC

def offset (L m j : ℕ) := j*L/m
def stripe (L m j z : ℕ) := (z+offset L m j)/L
def inside (L m j z : ℕ) := (z+offset L m j)%L
def crossings (L m j z h : ℕ) := stripe L m j (z+h) - stripe L m j z

variable {L m j z h K s : ℕ}

theorem shifted_floor (hL : 0 < L) (hm : 0 < m) (j z : ℕ) :
    stripe L m j z = (m*z/L+j)/m := by
  rw [stripe,offset,Nat.add_comm z,← Nat.add_mul_div_left _ _ hm,
    ← Nat.add_mul_div_right _ _ hL,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,
    Nat.mul_comm m L,Nat.add_comm]

theorem staircase (hm : 0 < m) (d : ℕ) :
    ∑ j ∈ range m, (d+j)/m = d := by
  induction d with
  | zero =>
    apply sum_eq_zero
    intro i hi
    rw [zero_add,Nat.div_eq_of_lt (mem_range.mp hi)]
  | succ d ih =>
    have he : ∑ j ∈ range (m+1), (d+j)/m = d + (d/m+1) := by
      rw [sum_range_succ,ih,Nat.add_div_right _ hm]
    rw [sum_range_succ'] at he
    simp only [Nat.add_zero] at he
    simp_rw [show ∀ j, d+1+j = d+(j+1) by intros;omega]
    omega

theorem stripe_sum (hL : 0 < L) (hm : 0 < m) (z : ℕ) :
    ∑ j ∈ range m, stripe L m j z = m*z/L := by
  simp_rw [shifted_floor hL hm]
  exact staircase hm _

theorem stripe_step (L m j z h : ℕ) :
    stripe L m j (z+h) = stripe L m j z + crossings L m j z h := by
  have hh : stripe L m j z ≤ stripe L m j (z+h) :=
    Nat.div_le_div_right (by omega)
  unfold crossings
  omega

theorem crossing_sum (hL : 0 < L) (hm : 0 < m) (z h : ℕ) :
    (L:ℝ)*∑ j ∈ range m, (crossings L m j z h:ℝ) ≤ m*(h:ℝ)+L := by
  have h1 := stripe_sum hL hm (z+h)
  simp_rw [fun i => stripe_step L m i z h] at h1
  rw [sum_add_distrib,stripe_sum hL hm] at h1
  have h2 := Nat.div_mul_le_self (m*(z+h)) L
  have h3 : m*z < m*z/L*L+L := Nat.lt_div_mul_add hL
  rw [← h1,Nat.add_mul,Nat.mul_add] at h2
  rw [← Nat.cast_sum]
  have hv : L*∑ j ∈ range m, crossings L m j z h ≤ m*h + L := by
    rw [Nat.mul_comm];omega
  exact_mod_cast hv

theorem crossing_bounds (hL : 0 < L) (m j z h : ℕ) :
    h/L ≤ crossings L m j z h ∧ crossings L m j z h ≤ h/L+1 ∧
    crossings L m j z h * L ≤ h+L := by
  let x := z + offset L m j
  have h1 : (x+h)/L = x/L + crossings L m j z h := by
    rw [show x+h=z+h+offset L m j by unfold x;omega]
    exact stripe_step L m j z h
  have h2 := Nat.mod_add_div (x+h) L
  rw [h1,Nat.mul_add,Nat.mul_comm L (crossings _ _ _ _ _)] at h2
  have h3 := Nat.mod_add_div x L
  have h4 := Nat.mod_lt x hL
  have h5 := Nat.mod_lt (x+h) hL
  have h6 := Nat.div_mul_le_self h L
  have h7 : h < h/L*L+L := Nat.lt_div_mul_add hL
  refine ⟨?_,?_,by omega⟩
  · by_contra! h
    have h8 := Nat.mul_le_mul_right L h
    rw [Nat.succ_mul] at h8
    omega
  · by_contra! hh
    have h8 := Nat.mul_le_mul_right L hh
    rw [Nat.succ_mul,Nat.succ_mul] at h8
    omega

theorem inside_ne (hh : 1 ≤ h) (hc : crossings L m j z h = 0) :
    inside L m j z ≠ inside L m j (z+h) := by
  have h1 := stripe_step L m j z h
  rw [hc,Nat.add_zero] at h1
  unfold stripe at h1
  have h2 := Nat.mod_add_div (z+h+offset L m j) L
  rw [h1] at h2
  have h3 := Nat.mod_add_div (z+offset L m j) L
  unfold inside
  omega

def modulus (K j r : ℕ) := K-2*(64*j+r)
def label (K L m j z r : ℕ) := stripe L m j z % modulus K j r

structure Safe (K L m s : ℕ) : Prop where
  hk : 16 ≤ K
  hl : 1 ≤ L
  hm : 1 ≤ m
  even : 2 ∣ K
  room : 256*m ≤ K
  sparse : 512*m*(2*s/L+1) < K*K

def Collision (K L m z h j r : ℕ) :=
  crossings L m j z h ≠ 0 ∧ label K L m j z r = label K L m j (z+h) r

variable {r i u : ℕ}

theorem Safe.modulus_bounds (hs : Safe K L m s) (hj : j < m) (hr : r < 64) :
    0 < modulus K j r ∧ K ≤ 2*modulus K j r ∧
    K-128*m ≤ modulus K j r ∧ modulus K j r ≤ K ∧ 2 ∣ modulus K j r := by
  have := hs.room
  have := hs.even
  have := hs.hk
  unfold modulus
  omega

theorem Safe.label_lt (hs : Safe K L m s) (hj : j < m) (z : ℕ) (hr : r < 64) :
    label K L m j z r < K := by
  obtain ⟨hp,_,_,hl,_⟩ := hs.modulus_bounds hj hr
  exact (Nat.mod_lt _ hp).trans_le hl

theorem Collision.dvd (hc : Collision K L m z h j r) : modulus K j r ∣ crossings L m j z h := by
  have he := hc.2
  unfold label at he
  rw [stripe_step] at he
  have h' : stripe L m j z + 0 ≡ stripe L m j z + crossings L m j z h [MOD modulus K j r] := he
  exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_iff_left rfl).mp h').symm

theorem Safe.large_lag (hs : Safe K L m s) (hj : j < m) (hr : r < 64)
    (hc : Collision K L m z h j r) : K*L ≤ 3*h := by
  have hg := (hs.modulus_bounds hj hr).2.1
  have hd := Nat.le_of_dvd (Nat.pos_of_ne_zero hc.1) hc.dvd
  have h1 := Nat.mul_le_mul_right L (hg.trans (Nat.mul_le_mul_left 2 hd))
  have h2 := Nat.mul_le_mul_right L hs.hk
  rw [Nat.mul_assoc] at h1
  have h3 := (crossing_bounds hs.hl m j z h).2.2
  omega

theorem close_moduli {a b d : ℕ} (ha : 0 < a)
    (hla : K ≤ 2*a) (hlb : K ≤ 2*b) (hlo : K-128*m ≤ a)
    (hhi : b ≤ K) (hd : d ≠ 0) (hda : a ∣ d) (hdb : b ∣ d)
    (hh : 512*m*d < K*K) : b ≤ a := by
  by_contra! he
  obtain ⟨v,hv⟩ := hdb
  have hv' : 0 < v := by by_contra! h;rw [show v=0 by omega,mul_zero] at hv;omega
  have hl : a ∣ (b-a)*v := by
    rw [Nat.sub_mul,← hv]
    exact Nat.dvd_sub hda (dvd_mul_right _ _)
  have h1 := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt he) hv') hl
  have h2 := h1.trans (Nat.mul_le_mul_right v (show b-a ≤ 128*m by omega))
  have h3 := Nat.mul_le_mul (hla.trans (Nat.mul_le_mul_left 2 h2)) hlb
  rw [hv] at hh
  nlinarith

theorem Safe.unique (hs : Safe K L m s) (hh : h ≤ 2*s)
    (hj : j < m) (hr : r < 64) (hi : i < m) (hu : u < 64)
    (hc : Collision K L m z h j r) (hd : Collision K L m z h i u) :
    j=i ∧ r=u := by
  obtain ⟨ha,ha',ha1,ha2,ha3⟩ := hs.modulus_bounds hj hr
  obtain ⟨hb,hb',hb1,hb2,hb3⟩ := hs.modulus_bounds hi hu
  have ht := ha3.trans hc.dvd
  have hv := hb3.trans hd.dvd
  obtain ⟨h1,h2,_⟩ := crossing_bounds hs.hl m j z h
  obtain ⟨h3,h4,_⟩ := crossing_bounds hs.hl m i z h
  have he : crossings L m i z h = crossings L m j z h := by omega
  have hh' := hd.dvd
  rw [he] at hh'
  have hu' : 512*m*crossings L m j z h < K*K :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (h2.trans
      (Nat.add_le_add_right (Nat.div_le_div_right hh) _))) hs.sparse
  have h5 := close_moduli ha ha' hb' ha1 hb2 hc.1 hc.dvd hh' hu'
  have h6 := close_moduli hb hb' ha' hb1 ha2 hc.1 hh' hc.dvd hu'
  unfold modulus at ha hb h5 h6
  omega

namespace Frame
variable (F : Frame)

def row (m j z r : ℕ) :=
  F.part r (label F.K F.L m j z r) (inside F.L m j z)
def payment (m j z h : ℕ) :=
  ∑ r ∈ range 64, interiorDistance (F.row m j z r) (F.row m j (z+h) r)
def clean (m j z h : ℕ) := ∀ r < 64, ¬ Collision F.K F.L m z h j r
def premium := 9/4*(F.K-1:ℝ)
def mainWord (m z : ℕ) := serial m fun j => serial 64 (F.row m j z)

theorem main_length (m z : ℕ) : (F.mainWord m z).length = m*F.N := by
  simp only [mainWord,serial_length,row,part_length,length_sum,sum_const,card_range,smul_eq_mul]

theorem main_dist (m z h : ℕ) :
    (∑ j ∈ range m, F.payment m j z h) ≤
      interiorDistance (F.mainWord m z) (F.mainWord m (z+h)) := by
  unfold mainWord
  apply le_trans _ (idist_serial (by intros;simp [serial_length,row,part_length]))
  exact sum_le_sum (fun j _ => idist_serial (by intros; simp [row,part_length]))

variable (hs : Safe F.K F.L m s)

include hs in
theorem clean_bound (hj : j < m) (hh : 1 ≤ h) (hc : F.clean m j z h) :
    3/4*F.N - 320*F.M ≤ F.payment m j z h ∧
    3/4*F.N - 320*F.M + F.premium*(1-crossings F.L m j z h:ℝ) ≤ F.payment m j z h := by
  have hi (u : ℕ) : inside F.L m j u < F.L := Nat.mod_lt _ hs.hl
  have hm : 0 ≤ (F.M:ℝ) := by positivity
  have hk : (2:ℝ) ≤ F.K := by exact_mod_cast F.kg
  unfold payment row
  by_cases he : crossings F.L m j z h = 0
  · have hl : label F.K F.L m j (z+h) = label F.K F.L m j z := by
      funext i; rw [label,label,stripe_step,he,Nat.add_zero]
    rw [hl,he,premium,Nat.cast_zero]
    have hb := F.shared (hi z) (hi (z+h)) (inside_ne hh he) (label F.K F.L m j z)
    unfold score at hb
    constructor <;> linarith
  have hb := F.all_distinct (fun _ hr => hs.label_lt hj z hr) (fun _ hr => hs.label_lt hj (z+h) hr)
    (fun r hr e => hc r hr ⟨he,e⟩) (hi z) (hi (z+h))
  unfold score at hb
  have h1 : (1:ℝ) ≤ crossings F.L m j z h := by exact_mod_cast Nat.pos_of_ne_zero he
  have h2 : 0 ≤ F.premium := by unfold premium; linarith
  constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos h2 (sub_nonpos.mpr h1)]

include hs in
theorem affected (hj : j < m) (hh : h ≤ 2*s) (hr : r < 64)
    (hc : Collision F.K F.L m z h j r) :
    3/4*F.N - 320*F.M - 3/4*F.L - 9/256*F.K*F.L ≤ F.payment m j z h := by
  have hi (u : ℕ) : inside F.L m j u < F.L := Nat.mod_lt _ hs.hl
  have he (u : ℕ) (hu : u ∈ range 64) :
      3/4*(F.width u:ℝ) - 3/4*(F.L/64:ℝ) - 5*F.M -
        (if u=r then 9/256*(F.K:ℝ)*F.L else 0) ≤
      interiorDistance (F.row m j z u) (F.row m j (z+h) u) := by
    have hu' := mem_range.mp hu
    split
    next e =>
      have hw : (F.width u:ℝ) ≤ 3*F.K*F.Q := by
        rw [width_as_real]
        have hk : (2:ℝ) ≤ F.K := by exact_mod_cast F.kg
        have hb : 0 ≤ (bit (decide (u=0)):ℝ) := by positivity
        nlinarith [mul_nonneg (show (0:ℝ) ≤ F.K-1 by linarith) hb,
          Nat.cast_nonneg (α := ℝ) F.Q]
      unfold interiorDistance
      rw [L,Nat.cast_mul]
      norm_num
      linarith [Nat.cast_nonneg (α := ℝ) F.Q,Nat.cast_nonneg (α := ℝ) F.M,reads_zero
        (diff (F.row m j z u) (F.row m j (z+h) u))]
    next e =>
      rw [sub_zero]
      exact F.single (hs.label_lt hj z hu') (hs.label_lt hj (z+h) hu')
        (fun h => e (hs.unique hh hj hu' hj hr ⟨hc.1,h⟩ hc).2) (hi _) (hi _) u
  have ht := sum_le_sum (s := range 64) he
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← Finset.mul_sum,← Nat.cast_sum,
    length_sum,sum_ite_eq',ite_eq_left (mem_range.mpr hr),sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul] at ht
  norm_num at ht
  unfold payment
  linarith

include hs in
theorem with_collision (hj : j < m) (hh : h ≤ 2*s) (hp : 1 ≤ h) (hr : r < 64)
    (hc : Collision F.K F.L m z h j r) :
    m*(3/4*F.N-320*F.M:ℝ)+F.L ≤ (∑ j ∈ range m, F.payment m j z h) + h := by
  have he (i : ℕ) (hi : i ∈ range m) :
      (3/4*F.N-320*F.M:ℝ) - (if i=j then 3/4*(F.L:ℝ) + 9/256*F.K*F.L else 0) ≤
      F.payment m i z h := by
    split
    next e => subst i; linarith [F.affected hs hj hh hr hc]
    next e =>
      rw [sub_zero]
      exact (F.clean_bound hs (mem_range.mp hi) hp (fun u hu c =>
        e (hs.unique hh (mem_range.mp hi) hu hj hr c hc).1)).1
  have ht := sum_le_sum (s := range m) he
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq',ite_eq_left (mem_range.mpr hj)] at ht
  have hh' : (F.K:ℝ)*F.L ≤ 3*h := by exact_mod_cast hs.large_lag hj hr hc
  have hk : (16:ℝ) ≤ F.K := by exact_mod_cast hs.hk
  nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) F.L)]

theorem premium_nonneg : 0 ≤ F.premium := by
  have hk : (2:ℝ) ≤ F.K := by exact_mod_cast F.kg
  unfold premium;linarith

include hs in
theorem bonus_bound {D : ℕ} (hd : D ≤ F.L) (ht : (D:ℝ)-F.premium-1 ≤ m*F.premium)
    (hh : h ≤ 2*s) (hp : 1 ≤ h) (z : ℕ) :
    m*(3/4*F.N-320*F.M:ℝ) + D - 2*F.premium-1 ≤
      interiorDistance (F.mainWord m z) (F.mainWord m (z+h)) + h := by
  apply le_trans _ (add_le_add_left (F.main_dist m z h) _)
  have hd' : (D:ℝ) ≤ F.L := by exact_mod_cast hd
  have ha := F.premium_nonneg
  by_cases hx : ∃ j < m, ∃ r < 64, Collision F.K F.L m z h j r
  · obtain ⟨j,hj,r,hr,hc⟩ := hx
    linarith [F.with_collision hs hj hh hp hr hc]
  push Not at hx
  have he (j : ℕ) (hj : j ∈ range m) := F.clean_bound hs (mem_range.mp hj) hp (hx j (mem_range.mp hj))
  by_cases hl : F.L ≤ h
  · have hh' : (F.L:ℝ) ≤ h := by exact_mod_cast hl
    have hb := sum_le_sum (s := range m) (fun j hj => (he j hj).1)
    rw [sum_const,card_range,nsmul_eq_mul] at hb
    linarith
  have hb := sum_le_sum (s := range m) (fun j hj => (he j hj).2)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul,mul_one] at hb
  have hl' : (h:ℝ) < F.L := by exact_mod_cast (lt_of_not_ge hl)
  have hf := mul_le_mul_of_nonneg_left (crossing_sum hs.hl hs.hm z h) ha
  have hg := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hl'.le)
  have hi := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) h)
  have hL : 0 < (F.L:ℝ) := by exact_mod_cast hs.hl
  apply le_of_mul_le_mul_left _ hL
  linarith [mul_le_mul_of_nonneg_left hb hL.le,
    mul_nonneg ha (Nat.cast_nonneg (α := ℝ) h),Nat.cast_nonneg (α := ℝ) h]

end Frame
end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! The remaining parity slots can be filled by short blocks with
prime moduli. Only the elementary Chebyshev estimate is needed. -/
open Finset Real
namespace InfoTheory.PaperProofs.SymbolPairFCC

def primeAt (i : ℕ) := Nat.nth Nat.Prime i
def tailWord (U : Library) (o : OrderPair) (q z : ℕ) :=
  serial q fun j => unitBlock U o 1 (z % primeAt j)

variable {j q z h x : ℕ} {o : OrderPair}

theorem prime_range (hj : j < Nat.primeCounting x) : primeAt j ≤ x := by
  by_contra! ht
  have h1 := Nat.monotone_primeCounting' ht
  rw [primeAt,Nat.primeCounting'_nth_eq] at h1
  exact hj.not_ge h1

theorem repeats_bound (hh : 1 ≤ h) (hu : h < 2^x) (q : ℕ) :
    #{j ∈ range q | primeAt j ∣ h} ≤ x := by
  have hi : Function.Injective primeAt := by
    intro i j he
    simpa [primeAt] using congrArg Nat.primeCounting' he
  have h1 : ({j ∈ range q | primeAt j ∣ h}.image primeAt) ⊆ h.primeFactors := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_nth_prime _,(mem_filter.mp hi).2,by omega⟩
  have h2 := card_le_card h1
  rw [card_image_of_injective _ hi] at h2
  have h3 : 2^h.primeFactors.card ≤ h := by
    apply le_trans _ (Nat.le_of_dvd hh (Nat.prod_primeFactors_dvd h))
    rw [← prod_const]
    exact prod_le_prod (fun i hi => (Nat.mem_primeFactors.mp hi).1.two_le)
  exact h2.trans (le_of_lt (lt_of_not_ge (fun he =>
    hu.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) he).trans h3))))

theorem tail_length (U : Library) (ho : 2 ≤ o.a) (q z : ℕ) :
    (tailWord U o q z).length = q*bitCount o 1 := by
  simp [tailWord,serial_length,unit_length U ho]

theorem tail_dist (U : Library) (ho : 2 ≤ o.a) (hb : o.b = 0)
    (hq : q ≤ Nat.primeCounting o.size) (hh : 1 ≤ h) (hu : h < 2^x) (z : ℕ) :
    3/4*(q:ℝ)*bitCount o 1 - 3/4*(x:ℝ)*bitCount o 1 ≤
      interiorDistance (tailWord U o q z) (tailWord U o q (z+h)) := by
  let f (i j : ℕ) := unitBlock U o 1 (i%primeAt j)
  have hle : 3/4*(bitCount o 1:ℝ) ≤ promise o 1 := by
    have h1 := supply_exact ho
    have h2 : 3*bitCount o 1 ≤ 4*promise o 1 := by
      simp only [bitCount,promise,hb,pow_zero,mul_one,one_mul]
      omega
    linarith [show 3*(bitCount o 1:ℝ) ≤ 4*promise o 1 by exact_mod_cast h2]
  have hi (j : ℕ) (hj : j ∈ range q) :
      3/4*(bitCount o 1:ℝ) - (if primeAt j ∣ h then 3/4*(bitCount o 1:ℝ) else 0) ≤
        interiorDistance (f z j) (f (z+h) j) := by
    split
    · rw [sub_self]
      exact reads_zero _
    next hn =>
      rw [sub_zero]
      have hm (v : ℕ) : v%primeAt j < o.size :=
        lt_of_lt_of_le (Nat.mod_lt _ (Nat.prime_nth_prime j).pos)
          (prime_range ((mem_range.mp hj).trans_le hq))
      apply hle.trans
      apply unit_distance U ho _ (hm _) (hm _)
      intro he
      have he' : z+0 ≡ z+h [MOD primeAt j] := he
      exact hn (Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_iff_left rfl).mp he').symm)
  have ht := sum_le_sum (s := range q) hi
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at ht
  have hc : (#{j ∈ range q | primeAt j ∣ h}:ℝ) ≤ x := by exact_mod_cast repeats_bound hh hu q
  apply le_trans _ (idist_serial (n := q) (f := f z) (g := f (z+h))
    (by intros; simp [f,unit_length U ho]))
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) (bitCount o 1))]

theorem prime_supply (hx : 10000 ≤ x) {P : ℕ} (hp : x^30 ≤ P) (hu : P ≤ 4*x^30) :
    37*x^26 ≤ Nat.primeCounting P := by
  have h1 : (10000:ℝ) ≤ x := by exact_mod_cast hx
  have h2 : (x:ℝ)^30 ≤ P := by exact_mod_cast hp
  have h3 : (P:ℝ) ≤ 4*x^30 := by exact_mod_cast hu
  have h4 : (1:ℝ) < (x:ℝ)^30 := one_lt_pow₀ (by linarith) (by decide)
  have h5 : (1:ℝ) < P := by linarith
  have hl : log (P+1:ℝ) ≤ 35*x := by
    apply le_trans (log_le_log (by positivity) (show (P:ℝ)+1 ≤ 5*x^30 by linarith))
    rw [log_mul (by norm_num) (by positivity),log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5),
      log_le_sub_one_of_pos (by linarith : (0:ℝ)<x)]
  have hl' : log (P:ℝ) ≤ 35*x :=
    (log_le_log (by linarith) (by linarith : (P:ℝ)≤P+1)).trans hl
  have hb : (1:ℝ)/2 ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at this
    linarith
  have he : (37:ℝ)*x^26 ≤ Nat.primeCounting P := by
    apply le_trans _ (Chebyshev.pi_ge _)
    apply (le_div_iff₀ (log_pos h5)).mpr
    have ht : (10000:ℝ) ≤ (x:ℝ)^3 :=
      h1.trans (le_self_pow₀ (by linarith) (by decide))
    have hv : (x:ℝ) ≤ (x:ℝ)^27 := le_self_pow₀ (by linarith) (by decide)
    linarith [mul_le_mul_of_nonneg_right ht (show (0:ℝ)≤(x:ℝ)^27 by positivity),
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) P),
      mul_le_mul_of_nonneg_left hl' (show (0:ℝ) ≤ (x:ℝ)^26 by positivity)]
  exact_mod_cast he

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Integer packing of the main and residual blocks. We use x near
s^(1/64). All overheads fit the single reserve 10000 x^31. -/
namespace InfoTheory.PaperProofs.SymbolPairFCC

structure Packing (s x : ℕ) where
  F : Frame
  o : OrderPair
  large : 10000 ≤ x
  sl : x^64 ≤ s
  su : s ≤ 2*x^64
  exp : 4*x^64 < 2^x
  kl : x^24 ≤ F.K
  ku : F.K ≤ 4*x^24
  ke : 2 ∣ F.K
  ll : x^32 ≤ F.L
  lu : F.L ≤ 3*x^32
  ls : 2*s ≤ F.L^2
  mu : F.M ≤ x
  pl : x^30 ≤ o.size
  pu : o.size ≤ 4*x^30
  oa : 2 ≤ o.a
  ob : o.b = 0

namespace Packing
variable {s x : ℕ} (A : Packing s x)

def D := 2*s/A.F.L
def R := (4*(2*s+1-A.D+10000*x^31)+2)/3
def m := A.R/A.F.N
def B := bitCount A.o 1
def q := (A.R%A.F.N+A.B-1)/A.B
def length := A.m*A.F.N+A.q*A.B
def program (U : Library) (z : ℕ) := A.F.mainWord A.m z ++ tailWord U A.o A.q z

include A in
theorem power (i : ℕ) : 10000 ≤ x^(i+1) := by
  have hx := A.large
  exact hx.trans (le_self_pow₀ (by omega) (by omega))

include A in
theorem grow {i j : ℕ} (h : i < j) : 10000*x^i ≤ x^j := by
  have hx := A.large
  calc
    _ ≤ x*x^i := Nat.mul_le_mul_right _ hx
    _ = x^(i+1) := (pow_succ' x i).symm
    _ ≤ x^j := Nat.pow_le_pow_right (by omega) h

theorem basic : 10000 ≤ A.F.K ∧ 10000 ≤ A.F.L ∧ 10000 ≤ A.o.size := by
  exact ⟨(A.power 23).trans A.kl,(A.power 31).trans A.ll,(A.power 29).trans A.pl⟩

theorem main_size : x^56 ≤ A.F.N ∧ A.F.N ≤ 36*x^56 := by
  obtain ⟨hk,hl,_⟩ := A.basic
  have h1 : A.F.K*A.F.L ≤ 3*(A.F.K-1)*(A.F.L-1) := by
    have h2 := Nat.mul_le_mul (show A.F.K ≤ 3*(A.F.K-1)/2 by omega)
      (show A.F.L ≤ 2*(A.F.L-1) by omega)
    rw [← Nat.mul_assoc] at h2
    exact h2.trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
  unfold Frame.N
  constructor
  · rw [show 56=24+32 by decide,pow_add]
    exact (Nat.mul_le_mul A.kl A.ll).trans h1
  calc
    _ ≤ 3*(4*x^24)*(3*x^32) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) A.ku))
        (le_trans (Nat.sub_le _ _) A.lu)
    _ = _ := by ring

theorem extra_size : x^30 ≤ A.B ∧ A.B ≤ 12*x^30 := by
  have := A.basic.2.2
  have := A.pl
  have := A.pu
  unfold B bitCount
  omega

theorem discount : A.D ≤ A.F.L ∧ A.D*A.F.L ≤ 2*s ∧ A.D ≤ s := by
  have hl := A.basic.2.1
  have h1 : A.D*A.F.L ≤ 2*s := Nat.div_mul_le_self _ _
  have h2 := A.ls
  rw [pow_two] at h2
  exact ⟨Nat.le_of_mul_le_mul_right (h1.trans h2) (by omega),h1,by
    have := (Nat.mul_le_mul_left A.D (show 2 ≤ A.F.L by omega)).trans h1
    omega⟩

theorem target : s ≤ A.R ∧ A.R ≤ 8*x^64 ∧
    4*(2*s+1+10000*x^31) ≤ 3*A.R+4*A.D ∧
    3*A.R+4*A.D ≤ 4*(2*s+1+10000*x^31)+2 := by
  have := A.discount.2.2
  have := A.grow (by decide : 31 < 63)
  have := A.grow (by decide : 63 < 64)
  have : 10000 ≤ x^63 := A.power 62
  have := A.su
  unfold R
  omega

theorem count : 1 ≤ A.m ∧ A.m ≤ 8*x^8 := by
  have hb := (A.power 55).trans A.main_size.1
  have hc := A.grow (by decide : 56 < 64)
  have hd := A.main_size.2
  have he := A.sl.trans A.target.1
  constructor
  · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have ht : A.R ≤ 8*x^8*A.F.N := by
    calc
      _ ≤ 8*x^64 := A.target.2.1
      _ = 8*x^8*x^56 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ A.main_size.1
  exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans ht) (by omega)

theorem fill : A.R ≤ A.length ∧ A.length ≤ A.R+A.B ∧ A.q ≤ 37*x^26 := by
  have hb := (A.power 29).trans A.extra_size.1
  have hn := (A.power 55).trans A.main_size.1
  have h1 : A.m*A.F.N + A.R%A.F.N = A.R := Nat.div_add_mod' _ _
  have h2 := Nat.mod_lt A.R (show 0<A.F.N by omega)
  have h3 : A.q*A.B ≤ A.R%A.F.N+A.B-1 := Nat.div_mul_le_self _ _
  have h4 : A.R%A.F.N+A.B-1 < A.q*A.B+A.B := Nat.lt_div_mul_add (by omega)
  have h5 : A.F.N+A.B ≤ 37*x^26*A.B := by
    calc
      _ ≤ 36*x^56 + 12*x^30 := Nat.add_le_add A.main_size.2 A.extra_size.2
      _ ≤ 37*x^56 := by have := A.grow (by decide : 30 < 56);omega
      _ = 37*x^26*x^30 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ A.extra_size.1
  unfold length
  exact ⟨by omega,by omega,Nat.le_of_mul_le_mul_right (by omega) (by omega : 0<A.B)⟩

theorem safety : Safe A.F.K A.F.L A.m s := by
  obtain ⟨hk,hl,_⟩ := A.basic
  obtain ⟨h1,h2⟩ := A.count
  have h3 := A.kl
  have h4 := A.grow (by decide : 8 < 24)
  refine ⟨by omega,by omega,h1,A.ke,by omega,?_⟩
  have h5 : A.D+1 ≤ 4*x^32 := by
    have := A.discount.1
    have := A.lu
    have := A.power 31
    omega
  calc
    _ ≤ 512*(8*x^8)*(4*x^32) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h5
    _ = 16384*x^40 := by ring
    _ < x^48 := by
      have := A.grow (by decide : 40 < 41)
      have := A.grow (by decide : 41 < 48)
      have : 10000 ≤ x^40 := A.power 39
      omega
    _ = x^24*x^24 := by ring
    _ ≤ _ := Nat.mul_le_mul h3 h3

theorem demand : (A.D:ℝ)-A.F.premium-1 ≤ A.m*A.F.premium := by
  have hl : (1:ℝ) ≤ A.F.L := by exact_mod_cast A.safety.hl
  have hn' : 1 ≤ A.F.K := by have := A.safety.hk;omega
  have he : 3/4*(A.F.N:ℝ) = A.F.premium*(A.F.L-1) := by
    rw [Frame.N,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hn',Nat.cast_sub A.safety.hl,Frame.premium]
    push_cast
    ring
  have h1 : (A.D:ℝ)*A.F.L ≤ 2*(s:ℝ) := by exact_mod_cast A.discount.2.1
  have h2 : (A.D:ℝ) ≤ A.F.L := by exact_mod_cast A.discount.1
  have h3 : 8*(s:ℝ) ≤ 3*A.R+4*(A.D:ℝ) := by
    exact_mod_cast (show 8*s ≤ 3*A.R+4*A.D by have := A.target.2.2.1;omega)
  have h4 : (A.R:ℝ) ≤ A.m*A.F.N+A.F.N := by
    exact_mod_cast (Nat.lt_div_mul_add (a := A.R) (show 0 < A.F.N by
      have := (A.power 55).trans A.main_size.1;omega)).le
  have h5 := A.F.premium_nonneg
  have h6 : 0 ≤ (A.m:ℝ)*A.F.premium := mul_nonneg (by positivity) h5
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < A.F.L by linarith)
  linarith [congrArg (fun u : ℝ => (A.m:ℝ)*u) he]

theorem reserve :
    320*(A.m:ℝ)*A.F.M+2*A.F.premium+1+3/4*x*A.B ≤ 10000*(x:ℝ)^31 := by
  have h1 : A.m*A.F.M ≤ 8*x^9 :=
    (Nat.mul_le_mul A.count.2 A.mu).trans (by apply le_of_eq;ring)
  have h2 : x*A.B ≤ 12*x^31 :=
    (Nat.mul_le_mul_left x A.extra_size.2).trans (by apply le_of_eq;ring)
  have h3 : 1280*(A.m:ℝ)*A.F.M+18*A.F.K+4+3*x*A.B ≤ 40000*(x:ℝ)^31 := by
    exact_mod_cast (show 1280*A.m*A.F.M+18*A.F.K+4+3*x*A.B ≤ 40000*x^31 by
      rw [Nat.mul_assoc,Nat.mul_assoc 3]
      have := A.ku
      have := A.grow (by decide : 9 < 31)
      have := A.grow (by decide : 24 < 31)
      have : 10000 ≤ x^31 := A.power 30
      omega)
  unfold Frame.premium
  linarith

theorem reliable (U : Library) : Reliable s 1 A.length (A.program U) := by
  constructor
  · intro z
    rw [program,List.length_append,Frame.main_length,tail_length U A.oa]
    rfl
  intro z h hh
  by_cases he : h ≤ 2*s
  · have hx : h < 2^x := lt_of_le_of_lt (by have := A.su; omega) A.exp
    have hq := A.fill.2.2.trans (prime_supply A.large A.pl A.pu)
    have ht := tail_dist U A.oa A.ob hq hh hx z
    change 3/4*(A.q:ℝ)*A.B-3/4*(x:ℝ)*A.B ≤ _ at ht
    have hm := A.F.bonus_bound A.safety A.discount.1 A.demand he hh z
    have hc := idist_append (show (A.F.mainWord A.m z).length =
      (A.F.mainWord A.m (z+h)).length by rw [Frame.main_length,Frame.main_length])
      (tailWord U A.o A.q z) (tailWord U A.o A.q (z+h))
    have hr : 4*(2*(s:ℝ)+1+10000*(x:ℝ)^31) ≤ 3*(A.m*A.F.N+A.q*A.B:ℝ)+4*A.D := by
      exact_mod_cast (show 4*(2*s+1+10000*x^31) ≤ 3*(A.m*A.F.N+A.q*A.B)+4*A.D by
        have := A.target.2.2.1
        have hf := A.fill.1
        unfold length at hf; omega)
    unfold program
    push_cast
    linarith [A.reserve]
  have hb : 2*(s:ℝ)+1 ≤ h := by exact_mod_cast (show 2*s+1 ≤ h by omega)
  unfold interiorDistance
  push_cast
  linarith [reads_zero (diff (A.program U z) (A.program U (z+h)))]

theorem price : 3*A.length+4*A.D ≤ 8*s+41000*x^31 := by
  have := A.target.2.2.2
  have := A.fill.2.1
  have := A.extra_size.2
  have := A.grow (by decide : 30 < 31)
  have : 10000 ≤ x^31 := A.power 30
  omega

end Packing
end InfoTheory.PaperProofs.SymbolPairFCC
end
