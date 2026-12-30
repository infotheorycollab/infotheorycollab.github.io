module
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Balls
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Regular

/-! Cross-polytope packings, guarded cells and the superlinear staircase. -/
@[expose] public section
noncomputable section

/-! ## Density -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Joint
open Finset
open scoped Classical

open Filter Real
open scoped Topology
variable {r n q t L b c : ℕ} [NeZero q] {S a : ℝ}

/-- Translative unit cross-polytope packings in a cube. Translate the cube
to start at −1 in each coordinate. Every whole ball is then inside the
cube exactly when its center is between 0 and S−2. -/
structure Motif (r n : ℕ) (S : ℝ) where
  pt : Fin n → Option (Fin r) → ℝ
  low : ∀ i k, 0 ≤ pt i k
  high : ∀ i k, pt i k ≤ S-2
  sep : ∀ i j, i ≠ j → 2 ≤ ∑ k, |pt i k-pt j k|

def volume (r : ℕ) := (2:ℝ)^(r+1)/(r+1).factorial

def offers (r : ℕ) := {x : ℝ | ∃ n : ℕ, ∃ S : ℝ, 2 ≤ S ∧ Nonempty (Motif r n S) ∧
  x=volume r*n/S^(r+1)}

/-- Supremal translative packing density, in the finite-cube convention.
Copies of any cube tile space, and any packing restricted to a large cube
of centers fits in the concentric cube with two added units of side. -/
def density (r : ℕ) := sSup (offers r)
def gamma (r : ℕ) := (volume r/density r)^((r:ℝ)⁻¹)

theorem vol_pos (r : ℕ) : 0 < volume r := by unfold volume;positivity

theorem motif_card (p : Motif r n S) (hS : 2 ≤ S) :
    (n:ℝ) ≤ (((r:ℝ)+1)*S)^(r+1) := by
  let d := (r:ℝ)+1
  let K := ⌊d*S⌋₊
  have hd : 1 ≤ d := by unfold d;linarith [Nat.cast_nonneg (α := ℝ) r]
  have hd' : 0 < d := by linarith
  have h (i : Fin n) (k : Option (Fin r)) : ⌊d*p.pt i k⌋₊ < K := by
    have h₁ := Nat.floor_le (mul_nonneg hd'.le (p.low i k))
    have h₂ := Nat.lt_floor_add_one (d*S)
    apply Nat.cast_lt (α := ℝ) |>.mp
    unfold K
    nlinarith [p.high i k]
  let f (i : Fin n) (k : Option (Fin r)) := (⟨_,h i k⟩ : Fin K)
  have hi : Function.Injective f := by
    intro i j hij
    by_contra he
    have hh (k : Option (Fin r)) : d*|p.pt i k-p.pt j k| ≤ 1 := by
      have hk : ⌊d*p.pt i k⌋₊ = ⌊d*p.pt j k⌋₊ := congrArg Fin.val (congrFun hij k)
      have h₁ := Nat.floor_le (mul_nonneg hd'.le (p.low i k))
      have h₂ := Nat.lt_floor_add_one (d*p.pt i k)
      rw [hk] at h₁ h₂
      rw [← abs_of_pos hd',← abs_mul,abs_le]
      constructor <;> linarith [Nat.floor_le (mul_nonneg hd'.le (p.low j k)),
        Nat.lt_floor_add_one (d*p.pt j k)]
    have h₁ := sum_le_sum (s := univ) (fun k _ => hh k)
    rw [← mul_sum] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (p.sep i j he) hd'.le
    simp only [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,
      mul_one,Nat.cast_add,Nat.cast_one] at h₁
    change d*_ ≤ d at h₁
    linarith
  have hn := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fun,Fintype.card_option,Fintype.card_fin] at hn
  have hl : (K:ℝ) ≤ d*S := Nat.floor_le (by positivity)
  exact (show (n:ℝ) ≤ (K:ℝ)^(r+1) by exact_mod_cast hn).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hl _)

theorem bounded (r : ℕ) : BddAbove (offers r) := by
  refine ⟨volume r*((r:ℝ)+1)^(r+1),?_⟩
  rintro x ⟨n,S,hS,⟨p⟩,rfl⟩
  rw [div_le_iff₀ (by positivity),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (motif_card p hS) (vol_pos r).le

theorem density_pos (r : ℕ) : 0 < density r := by
  let p : Motif r 1 2 := ⟨fun _ _ => 0,by simp,by simp,
    fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  have h : volume r*(↑(1:ℕ):ℝ)/2^(r+1) ∈ offers r := ⟨1,2,le_rfl,⟨p⟩,rfl⟩
  have := vol_pos r
  exact lt_of_lt_of_le (by positivity) (le_csSup (bounded r) h)

theorem gamma_pos (r : ℕ) : 0 < gamma r :=
  Real.rpow_pos_of_pos (div_pos (vol_pos r) (density_pos r)) _

theorem gamma_pow (hr : 1 ≤ r) : gamma r ^ r = volume r/density r :=
  Real.rpow_inv_natCast_pow (div_pos (vol_pos r) (density_pos r)).le (by omega)
theorem aliases (x y : ZMod q) (b c : ℕ) :
    lee (x-y) ≤ gap (x.val+q*b) (y.val+q*c) := by
  have hx := x.val_lt
  have hy := y.val_lt
  have h₁ : b < c → q*b+q ≤ q*c := fun h => by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left q h
  have h₂ : c < b → q*c+q ≤ q*b := fun h => by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left q h
  unfold lee gap
  rw [sub_value]
  rcases lt_trichotomy b c with h|h|h
  · have := h₁ h
    split <;> omega
  · subst c
    split <;> omega
  · have := h₂ h
    split <;> omega

omit [NeZero q] in
theorem duplicate (x : ZMod q) (h : b ≠ c) : q ≤ gap (x.val+q*b) (x.val+q*c) := by
  unfold gap
  rcases lt_or_gt_of_ne h with h|h
  · have := Nat.mul_le_mul_left q h
    rw [Nat.mul_succ] at this
    omega
  · have := Nat.mul_le_mul_left q h
    rw [Nat.mul_succ] at this
    omega

theorem box_offer {ι : Type} [Fintype ι] (p : ι → Option (Fin r) → ℕ)
    (ha : 0 < a) (hh : ∀ i k, p i k ≤ L)
    (hs : ∀ i j, i ≠ j → 2*a ≤ ((∑ k, gap (p i k) (p j k):ℕ):ℝ)) :
    volume r*Fintype.card ι/((L:ℝ)/a+2)^(r+1) ≤ density r := by
  let e := (Fintype.equivFin ι).symm
  refine le_csSup (bounded r) ⟨Fintype.card ι,_,?_,⟨⟨fun i k => (p (e i) k:ℝ)/a,
    fun _ _ => by positivity,?_,?_⟩⟩,rfl⟩
  · linarith [show 0 ≤ L/a by positivity]
  · intro i k
    rw [add_sub_cancel_right]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hh _ _)) ha.le
  · intro i j hij
    have hx := hs _ _ (e.injective.ne hij)
    push_cast at hx
    simp only [← sub_div,abs_div,abs_of_pos ha,← gap_cast,← sum_div]
    exact (le_div_iff₀ ha).mpr hx

theorem lift_bound (hq : 2*t < q) (p : ℕ → Word q r) (hp : Chain 1 t p) (L : ℕ) :
    volume r*((L:ℝ)*q*(L:ℝ)^r)/((L:ℝ)*q/((t:ℝ)+1/2)+2)^(r+1) ≤ density r := by
  let I := Fin (L*q) × (Fin r → Fin L)
  let f (i : I) (k : Option (Fin r)) := k.elim i.1.val
    (fun j => (p i.1 j).val + q*(i.2 j).val)
  have hh (i : I) (k : Option (Fin r)) : f i k ≤ L*q := by
    cases k with
    | none => exact i.1.isLt.le
    | some j =>
      change (p i.1 j).val + q*(i.2 j).val ≤ L*q
      have := Nat.mul_le_mul_left q (i.2 j).isLt
      rw [Nat.mul_succ,Nat.mul_comm q L] at this
      have := (p i.1 j).val_lt
      omega
  have hs (i j : I) (h : i ≠ j) : 2*t+1 ≤ ∑ k, gap (f i k) (f j k) := by
    rw [Fintype.sum_option]
    by_cases he : i.1 = j.1
    · have hn : i.2 ≠ j.2 := fun he' => h (Prod.ext he he')
      obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
      refine le_trans (show 2*t+1 ≤ q from hq) (le_add_left (le_trans ?_
        (single_le_sum (f := fun k => gap (f i (some k)) (f j (some k))) (by simp) (mem_univ k))))
      simp only [f,Option.elim_some,he]
      exact duplicate _ (Fin.val_ne_of_ne hk)
    · refine (hp i.1 j.1 (by simpa using Fin.val_ne_of_ne he)).trans
        (Nat.add_le_add_left (sum_le_sum (fun k _ => aliases _ _ _ _)) _)
  have hb := box_offer (a := (t:ℝ)+1/2) f (by positivity) hh (fun i j h => by
    rw [show 2*((t:ℝ)+1/2) = ↑(2*t+1:ℕ) by push_cast;ring]
    exact Nat.cast_le.mpr (hs i j h))
  simpa [I,Fintype.card_fun] using hb
theorem translative (hq : 2*t < q) (hQ : 2 ≤ q) (hr : red .wt q 1 t ≤ r) :
    volume r * ((t:ℝ)+1/2)^(r+1) ≤ density r * (q:ℝ)^r := by
  obtain ⟨p,_,hp⟩ := pad (red_spec hQ one_pos).1 hr
  let a := (t:ℝ)+1/2
  have ha : 0 < a := by unfold a;positivity
  have hl := (((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).const_add (q/a)).pow (r+1)).const_mul
    (density r)
  rw [add_zero] at hl
  have hb : volume r*q ≤ density r*(q/a)^(r+1) := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_gt_atTop 0] with L hL
    have h := lift_bound hq p hp L
    rw [div_le_iff₀ (by positivity)] at h
    apply le_of_mul_le_mul_right _ (show 0 < (L:ℝ)^(r+1) by positivity)
    rw [mul_assoc (density r),← mul_pow,show (q/a+2/(L:ℝ))*L = (L:ℝ)*q/a+2 by field_simp,
      pow_succ (L:ℝ)]
    exact le_trans (le_of_eq (by ring)) h
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),pow_succ (q:ℝ)] at hb
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < q by positivity)
  change _ * a^(r+1)*_ ≤ _
  linarith

theorem continuous_two (ht : 1 ≤ t) :
    (2*(t:ℝ)+1)^3 ≤ 6*density 2*(threshold 2 t:ℝ)^2 := by
  obtain ⟨hq,inst,hr⟩ := (threshold_spec (r := 2) (by decide) ht).1
  have h := translative (two_large ht hq hr) hq hr
  norm_num [volume,Nat.factorial] at h
  linarith

theorem octahedron (hu : density 2 ≤ 0.972912750) :
    25 ≤ threshold 2 7 ∧ 30 ≤ threshold 2 8 := by
  have h (t : ℕ) (ht : 1 ≤ t) := (continuous_two ht).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 6))
      (sq_nonneg _))
  constructor
  · by_contra! hh
    have hx : (threshold 2 7:ℝ) ≤ 24 := by exact_mod_cast (show threshold 2 7 ≤ 24 by omega)
    nlinarith [h 7 (by decide),Nat.cast_nonneg (α := ℝ) (threshold 2 7)]
  · by_contra! hh
    have hx : (threshold 2 8:ℝ) ≤ 29 := by exact_mod_cast (show threshold 2 8 ≤ 29 by omega)
    nlinarith [h 8 (by decide),Nat.cast_nonneg (α := ℝ) (threshold 2 8)]


end InfoTheory.PaperProofs.LeeWeightFCLC.Joint

/-! ## Geometry -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Joint
open Finset
open scoped Classical

open Real
variable {q r n m M P t x y i j b c : ℕ} [NeZero q] {a S : ℝ}

theorem no_wrap (h : x ≡ y [MOD P]) (h₁ : x < y+P) (h₂ : y < x+P) : x=y := by
  rcases le_total x y with he|he
  · have hd := (Nat.modEq_iff_dvd' he).mp h
    by_contra! hn
    have := Nat.le_of_dvd (show 0 < y-x by omega) hd
    omega
  · have hd := (Nat.modEq_iff_dvd' he).mp h.symm
    by_contra! hn
    have := Nat.le_of_dvd (show 0 < x-y by omega) hd
    omega

theorem guard (hq : q=P*m) (hb : b<m) (hc : c<m)
    (hx : x+2*t<P) (hy : y+2*t<P)
    (hd : lee (((P*b+x:ℕ):ZMod q)-((P*c+y:ℕ):ZMod q)) ≤ 2*t) :
    b=c ∧ lee (((P*b+x:ℕ):ZMod q)-((P*c+y:ℕ):ZMod q)) = gap x y := by
  have hb' : P*b+P ≤ q := by rw [hq,← Nat.mul_succ];exact Nat.mul_le_mul_left _ hb
  have hc' : P*c+P ≤ q := by rw [hq,← Nat.mul_succ];exact Nat.mul_le_mul_left _ hc
  unfold lee at *
  rw [sub_value,ZMod.val_natCast_of_lt (show P*b+x<q by omega),
    ZMod.val_natCast_of_lt (show P*c+y<q by omega)] at hd ⊢
  unfold gap
  rcases lt_trichotomy b c with he|he|he
  · have := Nat.mul_le_mul_left P he
    rw [Nat.mul_succ] at this
    split at hd <;> omega
  · subst c
    split_ifs at * <;> omega
  · have := Nat.mul_le_mul_left P he
    rw [Nat.mul_succ] at this
    split at hd <;> omega

theorem space_round {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u-v| ≤ (gap ⌊u⌋₊ ⌊v⌋₊:ℝ)+1 := by
  rw [gap_cast,abs_le]
  constructor <;> linarith [Nat.floor_le hu,Nat.floor_le hv,Nat.lt_floor_add_one u,
    Nat.lt_floor_add_one v,le_abs_self ((⌊u⌋₊:ℝ)-⌊v⌋₊),neg_le_abs ((⌊u⌋₊:ℝ)-⌊v⌋₊)]

def tick (n i : ℕ) (x : ℝ) := i/n + ⌊x/n⌋₊

theorem time_round (hn : 0 < n) (hx : 0 ≤ a) :
    n*(tick n i a:ℝ) ≤ i+a ∧ i+a ≤ n*(tick n i a:ℝ)+2*n := by
  have hn' : (0:ℝ) < n := by positivity
  have h := Nat.cast_le (α := ℝ) |>.mpr (Nat.mul_div_le i n)
  have h' : i < n*(i/n)+n := by have := Nat.mod_add_div i n;have := Nat.mod_lt i hn;omega
  have hh := Nat.cast_lt (α := ℝ) |>.mpr h'
  have hl := (le_div_iff₀ hn').mp (Nat.floor_le (div_nonneg hx hn'.le))
  have hu := (div_lt_iff₀ hn').mp (Nat.lt_floor_add_one (a/n))
  unfold tick
  push_cast at h hh ⊢
  constructor <;> linarith

theorem local_time {u v : ℝ} (hn : 0 < n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u+2*t+2*n < (n*M:ℕ)) (hv' : v+2*t+2*n < (n*M:ℕ))
    (hd : gap i j ≤ 2*t) (he : tick n i u ≡ tick n j v [MOD M]) :
    |u-v| ≤ (gap i j:ℝ)+2*n ∧ (i%n = j%n → u=v → i=j) := by
  have h := time_round (i := i) hn hu
  have h' := time_round (i := j) hn hv
  have hj : (i:ℝ)-j ≤ gap i j := by rw [gap_cast];exact le_abs_self _
  have hi : -((i:ℝ)-j) ≤ gap i j := by rw [gap_cast];exact neg_le_abs _
  have hh : (gap i j:ℝ) ≤ 2*t := by exact_mod_cast hd
  have ht : n*tick n i u = n*tick n j v := by
    apply no_wrap (he.mul_left' n) <;> apply Nat.cast_lt (α := ℝ) |>.mp <;>
      push_cast at * <;> linarith
  have ht' := congrArg (Nat.cast (R := ℝ)) ht
  push_cast at ht'
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  intro h₁ h₂
  subst v
  have he' := Nat.eq_of_mul_eq_mul_left hn ht
  unfold tick at he'
  rw [← Nat.mod_add_div i n,← Nat.mod_add_div j n,h₁,Nat.add_right_cancel he']
set_option maxHeartbeats 500000 in
theorem motif_chain (p : Motif r n S) (hn : 0<n) (hm : 0<m) (hM : M=m^r)
    (hP : P=n*M) (hq : q=P*m) (ha : 0 < a) (hS : a*S=P)
    (ht : 2*(t:ℝ)+2*n+r < 2*a) : Feasible .wt q 1 t r := by
  have hM' : 0 < M := hM.symm ▸ pow_pos hm _
  let e : Fin M ≃ (Fin r → Fin m) := Fintype.equivOfCardEq (by simp [hM])
  let idx (i : ℕ) : Fin n := ⟨i%n,Nat.mod_lt _ hn⟩
  let X (i : ℕ) (k : Option (Fin r)) := a*p.pt (idx i) k
  have hX (i : ℕ) (k : Option (Fin r)) : 0 ≤ X i k := mul_nonneg ha.le (p.low _ _)
  have hX' (i : ℕ) (k : Option (Fin r)) : X i k+2*t+2*n < P := by
    unfold X
    linarith [mul_le_mul_of_nonneg_left (p.high (idx i) k) ha.le,Nat.cast_nonneg (α := ℝ) r]
  have hX'' (i : ℕ) (k : Option (Fin r)) : ⌊X i k⌋₊+2*t < P := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith [Nat.floor_le (hX i k),hX' i k]
  let cell (i : ℕ) := e ⟨tick n i (X i none)%M,Nat.mod_lt _ hM'⟩
  let f (i : ℕ) : Word q r := fun k => ↑(P*(cell i k).val+⌊X i (some k)⌋₊)
  refine ⟨f,trivial,fun i j hij => ?_⟩
  by_contra! h
  have hd : gap i j + leeDist (f i) (f j) ≤ 2*t := by omega
  have hc (k : Fin r) : cell i k = cell j k ∧
      |X i (some k)-X j (some k)| ≤ (lee (f i k-f j k):ℝ)+1 := by
    have hl : lee (f i k-f j k) ≤ 2*t := by
      refine le_trans (single_le_sum (f := fun l => lee (f i l-f j l)) (by simp) (mem_univ k)) ?_
      change leeDist (f i) (f j) ≤ _
      omega
    unfold f at hl ⊢
    obtain ⟨he,he'⟩ := guard hq (cell i k).isLt (cell j k).isLt
      (hX'' i (some k)) (hX'' j (some k)) hl
    refine ⟨Fin.ext he,?_⟩
    rw [he']
    exact space_round (hX i _) (hX j _)
  have he : cell i=cell j := funext fun k => (hc k).1
  have hg : tick n i (X i none) ≡ tick n j (X j none) [MOD M] :=
    congrArg Fin.val (e.injective he)
  obtain ⟨ht₁,ht₂⟩ := local_time hn (hX i none) (hX j none) (hP ▸ hX' i none)
    (hP ▸ hX' j none) (by omega : gap i j ≤ 2*t) hg
  have hne : idx i ≠ idx j := by
    intro h'
    have hi := ht₂ (congrArg Fin.val h') (by unfold X;rw [h'])
    exact hij (by rw [hi])
  have hs : 2*a ≤ ∑ k, |X i k-X j k| := by
    have hx := mul_le_mul_of_nonneg_left (p.sep _ _ hne) ha.le
    unfold X
    simp only [← mul_sub,abs_mul,abs_of_pos ha,← mul_sum]
    rw [mul_comm 2]
    exact hx
  rw [Fintype.sum_option] at hs
  have hw := sum_le_sum (s := univ) (fun k _ => (hc k).2)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hw
  have hu := Nat.cast_le (α := ℝ) |>.mpr hd
  unfold leeDist at hu
  push_cast at hu
  linarith

theorem box_upper (p : Motif r n S) (hS : 2 ≤ S) (hn : 0<n) (hm : 0<m)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (ha : ((t:ℝ)+n+r+1)*S ≤ n*(m:ℝ)^r) :
    threshold r t ≤ (n*m^r)*m := by
  let P := n*m^r
  let a := P/S
  have hP : (P:ℝ) = n*(m:ℝ)^r := by unfold P;push_cast;rfl
  have ha' : (t:ℝ)+n+r+1 ≤ a := (le_div_iff₀ (by positivity)).mpr (hP.symm ▸ ha)
  have ha₀ : 0 < a := lt_of_lt_of_le (by positivity) ha'
  have hp : (2:ℝ) ≤ P := by rw [hP];nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have hp' : 2 ≤ P := by exact_mod_cast hp
  have hq : 2 ≤ P*m := hp'.trans (Nat.le_mul_of_pos_right _ hm)
  let _ : NeZero (P*m) := ⟨by omega⟩
  refine (threshold_spec hr ht).2 ⟨hq,inferInstance,red_le ?_⟩
  exact motif_chain p hn hm rfl rfl rfl ha₀ (div_mul_cancel₀ _ (by positivity))
    (by linarith [Nat.cast_nonneg (α := ℝ) r])


end InfoTheory.PaperProofs.LeeWeightFCLC.Joint

/-! ## Threshold -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Joint
open Finset
open scoped Classical

open Filter Real
open scoped Topology
variable {r n t q : ℕ} {S a b x : ℝ}

def sideScale (r t : ℕ) := (t:ℝ)^((r:ℝ)⁻¹)
def power (r t : ℕ) := (t:ℝ)^(1+(r:ℝ)⁻¹)

theorem side_pow (hr : 1 ≤ r) (t : ℕ) : sideScale r t ^ r = t :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)

theorem power_eq (hr : 1 ≤ r) (ht : 0 < t) :
    power r t = sideScale r t^(r+1) := by
  rw [power,rpow_add (by positivity),rpow_one,pow_succ,side_pow hr]
  rfl

theorem side_top (hr : 1 ≤ r) : Tendsto (sideScale r) atTop atTop :=
  (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop

theorem unwrap (hr : 1 ≤ r) :
    ∀ᶠ t in atTop, 2*t < threshold r t := by
  filter_upwards [eventually_ge_atTop 1,eventually_gt_atTop ((4*r)^r)] with t ht he
  obtain ⟨hq,inst,hh⟩ := (threshold_spec hr ht).1
  have h := cube ht hq hh
  by_contra! hn
  let k := t/(2*r)+1
  have hk : t ≤ 2*r*k := by
    have hh := Nat.mod_lt t (show 0 < 2*r by positivity)
    unfold k
    nlinarith [Nat.mod_add_div t (2*r)]
  have hq' : threshold r t ≤ 4*r*k := by nlinarith
  have hu := h.trans (Nat.pow_le_pow_left hq' r)
  rw [mul_pow] at hu
  exact (not_le.mpr (show (4*r)^r < t+1 by omega))
    (le_of_mul_le_mul_right hu (by positivity))

theorem lim_lower (hr : 1 ≤ r) :
    ∀ᶠ t in atTop, gamma r ≤ threshold r t / power r t := by
  filter_upwards [eventually_ge_atTop 1,unwrap hr] with t ht he
  obtain ⟨hq,inst,hh⟩ := (threshold_spec hr ht).1
  have hd := density_pos r
  have hv := vol_pos r
  have hp := translative he hq hh
  rw [le_div_iff₀ (by unfold power;positivity)]
  apply le_of_pow_le_pow_left₀ (n := r) (by omega) (by positivity)
  rw [mul_pow,gamma_pow hr,power_eq hr ht,pow_right_comm,side_pow hr,
    div_mul_eq_mul_div,div_le_iff₀ hd,mul_comm _ (density r)]
  refine le_trans ?_ hp
  gcongr
  linarith

theorem near_density (hr : 1 ≤ r) (hx : gamma r < x) :
    ∃ n : ℕ, ∃ S : ℝ, ∃ c : ℝ, 0<n ∧ 2 ≤ S ∧ Nonempty (Motif r n S) ∧
      0 < c ∧ S < n*c^r ∧ n*c^(r+1) < x := by
  have hx' := (gamma_pos r).trans hx
  have hd := density_pos r
  have hv := vol_pos r
  have ht : volume r/x^r < density r := by
    rw [div_lt_iff₀ (by positivity),← div_lt_iff₀' hd,← gamma_pow hr]
    exact pow_lt_pow_left₀ hx (gamma_pos r).le (by omega)
  have ho : (offers r).Nonempty := by
    by_contra! he
    rw [density,he,Real.sSup_empty] at hd
    exact lt_irrefl _ hd
  obtain ⟨_,⟨n,S,hS,p,rfl⟩,hh⟩ := exists_lt_of_lt_csSup ho ht
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hh
  have h : S^(r+1) < n*x^r := by
    apply lt_of_mul_lt_mul_left _ hv.le
    linarith
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    intro he
    rw [he,Nat.cast_zero,zero_mul] at h
    exact (show 0 < S^(r+1) by positivity).not_gt h)
  let a := (S/n)^((r:ℝ)⁻¹)
  have ha : 0 < a := by unfold a;positivity
  have ha' : n*a^r = S := by
    unfold a
    rw [rpow_inv_natCast_pow (by positivity) (by omega),mul_div_cancel₀ _ (by positivity)]
  have hax : n*a^(r+1) < x := by
    rw [pow_succ,← mul_assoc,ha']
    by_contra! h'
    have h₁ := pow_le_pow_left₀ hx'.le h' r
    rw [mul_pow] at h₁
    rw [pow_succ] at h
    linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n),
      congrArg (fun y => S^r*y) ha']
  have hc : ContinuousAt (fun y : ℝ => (n:ℝ)*y^(r+1)) a := by fun_prop
  obtain ⟨c,hc,hc'⟩ := (eventually_mem_nhdsWithin.and
    ((hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi a))).eventually (gt_mem_nhds hax))).exists
  change a < c at hc
  refine ⟨n,S,c,hn,hS,p,ha.trans hc,?_,hc'⟩
  rw [← ha']
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hc ha.le (by omega)) (by positivity)
theorem lim_upper (hr : 1 ≤ r) (hx : gamma r < x) :
    ∀ᶠ t in atTop, (threshold r t:ℝ)/power r t < x := by
  obtain ⟨n,S,c,hn,hS,⟨p⟩,hc,hs,hc'⟩ := near_density hr hx
  let m (t : ℕ) := ⌈c*sideScale r t⌉₊
  have h := (tendsto_nat_ceil_mul_div_atTop hc.le).comp (side_top hr)
  have h₁ : Tendsto (fun t => (n:ℝ)*((m t:ℝ)/sideScale r t)^(r+1)) atTop
      (𝓝 ((n:ℝ)*c^(r+1))) := (h.pow (r+1)).const_mul _
  have h₂ := tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (((n:ℝ)+r+1)*S/(n*c^r-S))
  filter_upwards [h₁.eventually (gt_mem_nhds hc'),h₂,eventually_ge_atTop 1] with t hu ht ht'
  have ht₁ := (div_le_iff₀ (sub_pos.mpr hs)).mp ht
  have hm' : 0 < sideScale r t := by unfold sideScale;positivity
  have hm : 0 < m t := Nat.ceil_pos.mpr (by positivity)
  have ha : ((t:ℝ)+n+r+1)*S ≤ n*(m t:ℝ)^r := by
    have hl : c*sideScale r t ≤ m t := Nat.le_ceil _
    have hh := pow_le_pow_left₀ (by positivity) hl r
    rw [mul_pow,side_pow hr] at hh
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)]
  have hb := Nat.cast_le (α := ℝ) |>.mpr (box_upper p hS hn hm hr ht' ha)
  push_cast at hb
  rw [div_pow,← mul_div_assoc,pow_succ (m t:ℝ),← mul_assoc] at hu
  rw [power_eq hr ht']
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hb (by positivity)) hu

theorem threshold_limit (hr : 1 ≤ r) :
    Tendsto (fun t => (threshold r t:ℝ)/power r t) atTop (𝓝 (gamma r)) :=
  tendsto_order.mpr ⟨fun _ h => (lim_lower hr).mono fun _ hh => h.trans_le hh,
    fun _ h => lim_upper hr h⟩

theorem gamma_one : gamma 1 = 2 := by
  have hl := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hh := ((hl.const_mul 2).const_add 2).add (hl.pow 2)
  norm_num at hh
  apply tendsto_nhds_unique (threshold_limit (r := 1) le_rfl)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [threshold_one ht,power_eq (r := 1) le_rfl ht]
  simp only [sideScale,Nat.cast_one,inv_one,rpow_one,Nat.cast_add,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem gamma_two (hl : 18/19 ≤ density 2) (hu : density 2 ≤ 0.972912750) :
    gamma 2 = sqrt (4/(3*density 2)) ∧ 1.1706644 < gamma 2 ∧ gamma 2 ≤ sqrt (38/27) := by
  have he := gamma_pow (r := 2) (by decide)
  norm_num [volume,Nat.factorial] at he
  have h := density_pos 2
  have hg := gamma_pos 2
  refine ⟨?_,?_,?_⟩
  · rw [← sqrt_sq hg.le,he]
    congr 1
    ring
  · by_contra! hh
    have hu' : gamma 2^2*density 2 ≤ 1.1706644^2*0.972912750 := by gcongr
    rw [he] at hu'
    field_simp at hu'
    norm_num at hu'
  · rw [le_sqrt hg.le (by norm_num),he]
    field_simp
    linarith


end InfoTheory.PaperProofs.LeeWeightFCLC.Joint

/-! ## Staircase -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Joint
open Finset
open scoped Classical

open Filter Real
open scoped Topology
variable {q r t : ℕ} {a b : ℝ}

theorem iff_threshold [NeZero q] (hq : 2 ≤ q) (ht : 1 ≤ t) (hr : 1 ≤ r) :
    red .wt q 1 t ≤ r ↔ threshold r t ≤ q := by
  have hh := threshold_spec hr ht
  refine ⟨fun h => hh.2 ⟨hq,inferInstance,h⟩,fun h => ?_⟩
  obtain ⟨hp,inst,hs⟩ := hh.1
  exact (red_mono hp h one_pos).trans hs

def super (a b : ℝ) (t : ℕ) := ⌊a*(t:ℝ)^(1+b)⌋₊

theorem passes (ha : 0 < a) (hr : 1 ≤ r)
    (h : (r:ℝ)⁻¹ < b ∨ b=(r:ℝ)⁻¹ ∧ gamma r < a) :
    ∀ᶠ t in atTop, threshold r t ≤ super a b t := by
  obtain ⟨x,hx,hu⟩ : ∃ x, gamma r < x ∧ ∀ᶠ t : ℕ in atTop,
      x ≤ a*(t:ℝ)^(b-(r:ℝ)⁻¹) := by
    rcases h with h|⟨rfl,h⟩
    · exact ⟨gamma r+1,by linarith,(((tendsto_rpow_atTop (sub_pos.mpr h)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop ha).eventually_ge_atTop _⟩
    · exact ⟨a,h,Eventually.of_forall (fun _ => by simp)⟩
  filter_upwards [lim_upper hr hx,hu,eventually_gt_atTop 0] with t ht hh hp
  have hp' : (0:ℝ) < t := by positivity
  apply Nat.le_floor
  have h₁ := (div_lt_iff₀ (by unfold power;positivity)).mp (ht.trans_le hh)
  unfold power at h₁
  rw [mul_assoc,← rpow_add hp',show b-(r:ℝ)⁻¹+(1+(r:ℝ)⁻¹)=1+b by ring] at h₁
  exact h₁.le

theorem misses (ha : 0 < a) (hr : 1 ≤ r)
    (h : b < (r:ℝ)⁻¹ ∨ b=(r:ℝ)⁻¹ ∧ a < gamma r) :
    ∀ᶠ t in atTop, super a b t < threshold r t := by
  have hu : ∀ᶠ t : ℕ in atTop, a*(t:ℝ)^(b-(r:ℝ)⁻¹) < gamma r := by
    rcases h with h|⟨rfl,h⟩
    · have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp
        tendsto_natCast_atTop_atTop).const_mul a
      rw [mul_zero,neg_sub] at ht
      exact ht.eventually (gt_mem_nhds (gamma_pos _))
    · exact Eventually.of_forall (fun _ => by simpa)
  filter_upwards [lim_lower hr,hu,eventually_gt_atTop 0] with t ht hh hp
  have hp' : (0:ℝ) < t := by positivity
  apply Nat.cast_lt (α := ℝ) |>.mp
  have h₁ := (lt_div_iff₀ (by unfold power;positivity)).mp (hh.trans_le ht)
  unfold power at h₁
  rw [mul_assoc,← rpow_add hp',show b-(r:ℝ)⁻¹+(1+(r:ℝ)⁻¹)=1+b by ring] at h₁
  exact lt_of_le_of_lt (Nat.floor_le (by positivity)) h₁

theorem step_exact (hr : 1 ≤ r) (hu : ∀ᶠ t in atTop, threshold r t ≤ super a b t)
    (hl : ∀ᶠ t in atTop, r=1 ∨ super a b t < threshold (r-1) t) :
    ∀ᶠ t in atTop, 2 ≤ super a b t ∧ ∀ [NeZero (super a b t)], red .wt (super a b t) 1 t = r := by
  filter_upwards [hu,hl,eventually_ge_atTop 1] with t hu' hl' ht
  have hq := (threshold_spec hr ht).1.1.trans hu'
  refine ⟨hq,?_⟩
  intro inst
  have h₁ := (iff_threshold hq ht hr).mpr hu'
  rcases hl' with h|h
  · have h₂ := adjacent (t := t) (m := .wt) hq one_pos
    by_contra! he
    rw [show red .wt (super a b t) 1 t = 0 by omega,zero_mul] at h₂
    omega
  · by_cases he : r=1
    · have h₂ := adjacent (t := t) (m := .wt) hq one_pos
      by_contra! hh
      rw [show red .wt (super a b t) 1 t = 0 by omega,zero_mul] at h₂
      omega
    have := mt (iff_threshold hq ht (show 1 ≤ r-1 by omega)).mp h.not_ge
    omega

theorem staircase (ha : 0 < a) (hr : 1 ≤ r) (hb : (r:ℝ)⁻¹ < b)
    (hc : r=1 ∨ b < (↑(r-1):ℝ)⁻¹) :
    ∀ᶠ t in atTop, 2 ≤ super a b t ∧ ∀ [NeZero (super a b t)], red .wt (super a b t) 1 t = r := by
  apply step_exact hr (passes ha hr (Or.inl hb))
  by_cases he : r=1
  · exact Eventually.of_forall (fun _ => Or.inl he)
  exact (misses ha (show 1 ≤ r-1 by omega) (Or.inl (hc.resolve_left he))).mono
    (fun _ h => Or.inr h)

theorem critical_lo (ha : 0 < a) (hr : 1 ≤ r) (hh : a < gamma r) :
    ∀ᶠ t in atTop, 2 ≤ super a (r:ℝ)⁻¹ t ∧ ∀ [NeZero (super a (r:ℝ)⁻¹ t)],
      red .wt (super a (r:ℝ)⁻¹ t) 1 t = r+1 := by
  apply step_exact (by omega) (passes ha (by omega) (Or.inl (by gcongr;omega)))
  simpa [show r ≠ 0 by omega] using misses ha hr (Or.inr ⟨rfl,hh⟩)

theorem critical_hi (ha : 0 < a) (hr : 1 ≤ r) (hh : gamma r < a) :
    ∀ᶠ t in atTop, 2 ≤ super a (r:ℝ)⁻¹ t ∧ ∀ [NeZero (super a (r:ℝ)⁻¹ t)],
      red .wt (super a (r:ℝ)⁻¹ t) 1 t = r := by
  apply step_exact hr (passes ha hr (Or.inr ⟨rfl,hh⟩))
  by_cases he : r=1
  · exact Eventually.of_forall (fun _ => Or.inl he)
  have hm : 1 ≤ r-1 := by omega
  have hi : (r:ℝ)⁻¹ < (↑(r-1):ℝ)⁻¹ := by gcongr;omega
  exact (misses ha hm (Or.inl hi)).mono (fun _ h => Or.inr h)


end InfoTheory.PaperProofs.LeeWeightFCLC.Joint
