module
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Limit
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Small
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

section
/-! Operational asymptotics and horizon independence. -/
open Filter Topology Real
namespace InfoTheory.PaperProofs.SymbolPairFCC

def eventualRate (t T : ℕ) := limsup (fun k => (redundancy k t T:ℝ)) atTop
def scaled (α : ℝ) (t : ℕ) := eventualRate t ⌊α*t⌋₊ / t
def cp (α : ℝ) := optimum (⌊2/α⌋₊+1) α

variable {α β : ℝ} {H : ℕ}

theorem rate_le {t T K : ℕ} {B : ℝ} (h : ∀ k ≥ K, (redundancy k t T:ℝ) ≤ B) :
    eventualRate t T ≤ B := by
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) (fun _ => by positivity))
  exact eventually_atTop.mpr ⟨K,h⟩

theorem rate_ge {t T K : ℕ} {B : ℝ} (hT : 1 ≤ T)
    (h : ∀ k ≥ K, B ≤ (redundancy k t T:ℝ)) :
    B ≤ eventualRate t T := by
  obtain ⟨R,hR⟩ := uniform_bound t T hT
  refine le_limsup_of_le (f := atTop) ⟨(R:ℝ),?_⟩ ?_
  · exact eventually_atTop.mpr ⟨2,fun k hk => Nat.cast_le.mpr (hR k hk)⟩
  intro b hb
  obtain ⟨k,hk,h'⟩ := ((eventually_ge_atTop K).and hb).exists
  exact (h k hk).trans h'

theorem bins_eventually (hα : 0 < α) : ∀ᶠ t : ℕ in atTop, 2 ≤ ⌊α*t⌋₊ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/α)
  filter_upwards [eventually_ge_atTop n] with t ht
  have he : (n:ℝ) ≤ t := by exact_mod_cast ht
  apply Nat.le_floor
  push_cast
  linarith [mul_le_mul_of_nonneg_left he hα.le,(div_lt_iff₀ hα).mp hn]

theorem endpoint_error (hα : 0 < α) (hH : 2/α < H) :
    ∃ A : ℝ, ∀ᶠ t : ℕ in atTop,
      |eventualRate t ⌊α*t⌋₊ - t*optimum H α| ≤ A := by
  obtain ⟨A,n,hu⟩ := achieve hα hH
  obtain ⟨m,hl⟩ := lp_lower H hα
  refine ⟨max (A:ℝ) (3*(H+1)),?_⟩
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop m,bins_eventually hα]
    with t ht ht' h
  obtain ⟨K,hK⟩ := hl t ht'
  have h1 := rate_le (hu t ht)
  have h2 : (t:ℝ)*optimum H α - 3*(H+1) ≤ eventualRate t ⌊α*t⌋₊ := by
    apply rate_ge (K := K) (by omega)
    intro k hk
    linarith [hK k hk]
  rw [abs_le]
  exact ⟨by linarith [le_max_right (A:ℝ) (3*(H+1))],
    by linarith [le_max_left (A:ℝ) (3*(H+1))]⟩

theorem endpoint_limit (hα : 0 < α) (hH : 2/α < H) :
    Tendsto (scaled α) atTop (𝓝 (optimum H α)) := by
  obtain ⟨A,h⟩ := endpoint_error hα hH
  have ht := tendsto_const_div_atTop_nhds_zero_nat A
  have h1 : ∀ᶠ t : ℕ in atTop, optimum H α - A/t ≤ scaled α t ∧
      scaled α t ≤ optimum H α + A/t := by
    filter_upwards [h,eventually_ge_atTop 1] with t h0 hp
    have htp : (0:ℝ)<t := by exact_mod_cast hp
    rw [abs_le] at h0
    unfold scaled
    generalize eventualRate t ⌊α*t⌋₊ = R at h0 ⊢
    constructor <;> field_simp <;> linarith
  have hl : Tendsto (fun t : ℕ => optimum H α - A/t) atTop (𝓝 (optimum H α)) := by
    simpa using (tendsto_const_nhds (x := optimum H α)).sub ht
  have hu : Tendsto (fun t : ℕ => optimum H α + A/t) atTop (𝓝 (optimum H α)) := by
    simpa using (tendsto_const_nhds (x := optimum H α)).add ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (h1.mono (fun _ h => h.1)) (h1.mono (fun _ h => h.2))

theorem cp_limit (hα : 0 < α) : Tendsto (scaled α) atTop (𝓝 (cp α)) := by
  exact endpoint_limit hα (by push_cast; exact Nat.lt_floor_add_one _)

theorem cp_eq (hα : 0 < α) (hH : 2/α < H) : cp α = optimum H α := by
  exact tendsto_nhds_unique (cp_limit hα) (endpoint_limit hα hH)

theorem horizon_mono (hα : 0 < α) (h : α ≤ β) (hH : 2/α < H) :
    2/β < H := lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) hα h) hH

theorem cp_mono (hα : 0 < α) (h : α ≤ β) : cp β ≤ cp α := by
  obtain ⟨H,hH⟩ := exists_nat_gt (2/α)
  rw [cp_eq hα hH, cp_eq (hα.trans_le h) (horizon_mono hα h hH)]
  exact optimum_antitone H hα.le h

theorem cp_convex : ConvexOn ℝ (Set.Ioi 0) cp := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  simp only [smul_eq_mul]
  have h0 := lt_min hx hy
  have hz : min x y ≤ a*x+b*y := by
    linarith [mul_le_mul_of_nonneg_left (min_le_left x y) ha,
      mul_le_mul_of_nonneg_left (min_le_right x y) hb,
      congrArg (fun z => z * min x y) hab]
  obtain ⟨H,hH⟩ := exists_nat_gt (2/min x y)
  rw [cp_eq hx (horizon_mono h0 (min_le_left _ _) hH),
      cp_eq hy (horizon_mono h0 (min_le_right _ _) hH),
      cp_eq (h0.trans_le hz) (horizon_mono h0 hz hH),show b=1-a by linarith]
  exact optimum_convex H hx.le hy.le ha (by linarith)

theorem cp_piecewise (hα : 0 < α) :
    ∃ L : Finset (ℚ × ℚ), L.Nonempty ∧ ∀ x ≥ α, ∀ C,
      cp x ≤ C ↔ ∀ l ∈ L, (l.1:ℝ)+l.2*x ≤ C := by
  obtain ⟨H,hH⟩ := exists_nat_gt (2/α)
  obtain ⟨L,hl,h⟩ := finite_envelope H
  refine ⟨L,hl,?_⟩
  intro x hx C
  have hp := hα.trans_le hx
  rw [cp_eq hp (horizon_mono hα hx hH),← h x hp.le]
  refine ⟨?_,optimal⟩
  intro h0
  obtain ⟨m,hm,he⟩ := optimum_attained H hp.le
  exact ⟨m,hm,he.le.trans h0⟩

theorem cp_cosine (hα : 0 < α) :
    8/3 - 2*π/3*√α - α ≤ cp α := by
  apply ge_of_tendsto (cp_limit hα)
  filter_upwards [bins_eventually hα,eventually_ge_atTop 1] with t hT ht
  let T := ⌊α*t⌋₊
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hf : (T:ℝ) ≤ α*t := Nat.floor_le (by positivity)
  have hs : √((t:ℝ)*T) ≤ (t:ℝ)*√α := by
    have hh : (t:ℝ)*T ≤ (t*√α)^2 := by
      rw [mul_pow,Real.sq_sqrt hα.le]
      linarith [mul_le_mul_of_nonneg_left hf ht'.le]
    exact (Real.sqrt_le_iff).mpr ⟨by positivity,hh⟩
  unfold scaled
  rw [le_div_iff₀ ht']
  apply rate_ge (K := ⌈π*√((t:ℝ)/T)⌉₊*T+1) (T := T) (by omega)
  intro k hk
  have hc := cosine_bins ht hT hk
  change 8/3*(t:ℝ)-2*π/3*√((t:ℝ)*T)-T ≤ (redundancy k t T:ℝ) at hc
  linarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! The bi-infinite boundary-pair coordinate change. A finite circulation
has a stationary extension, represented as a positive functional on tests
of bi-infinite sequences. -/
open Finset
namespace InfoTheory.PaperProofs.SymbolPairFCC

abbrev Sequence := ℤ → Letter
def shift (i : ℤ) (s : Sequence) : Sequence := fun j => s (j+i)
def boundary (s : Sequence) : Sequence := fun i a => s (i-bit a) a
def endpoints (s : Sequence) : Sequence := fun i a => s (i+bit a) a
def onWindow (H : ℕ) (s : Sequence) : Windows H := fun i => s i.val

theorem coordinate_bijection :
    Function.LeftInverse endpoints boundary ∧ Function.RightInverse endpoints boundary ∧
    ∀ i s, boundary (shift i s) = shift i (boundary s) := by
  refine ⟨?_,?_,?_⟩
  · intro s; funext i a; simp [boundary,endpoints]
  · intro s; funext i a; simp [boundary,endpoints]
  · intro i s; funext j a
    unfold boundary shift
    rw [show j-bit a+i=j+i-bit a by omega]

abbrev Law := (Sequence → ℝ) → ℝ
def Extension {H : ℕ} (E : Law) (m : Flow H) :=
  (∀ f, (∀ s, 0 ≤ f s) → 0 ≤ E f) ∧
  (∀ f g, E (fun s => f s+g s) = E f + E g) ∧
  (∀ (v : ℝ) f, E (fun s => v*f s) = v*E f) ∧
  (∀ f, E (fun s => f (shift 1 s)) = E f) ∧
  (∀ g, E (fun s => g (onWindow H s)) = value m g)

def liftCycle (s : Phase) (N : ℕ) : Sequence := fun i => s ((i%N).toNat)

theorem cycle_extension (s : Phase) {N : ℕ} (hp : 0 < N) (H : ℕ)
    (h : ∀ i, s (i+N)=s i) : ∃ E : Law, Extension E (orbit s N H) := by
  let e (n : ℕ) := shift n (liftCycle s N)
  let E : Law := fun f => ∑ i ∈ range N, f (e i)
  have he (i : ℕ) : e (i+N) = e i := by
    funext j
    simp only [e, shift, liftCycle, Nat.cast_add, ← add_assoc, Int.add_emod_right]
  have hnat (n : ℕ) : s (n%N) = s n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < N
      · rw [Nat.mod_eq_of_lt hn]
      rw [Nat.mod_eq_sub_mod (by omega),ih (n-N) (by omega)]
      exact (h (n-N)).symm.trans (by rw [Nat.sub_add_cancel (by omega)])
  have hw (i : ℕ) : onWindow H (e i) = window s i H := by
    funext j
    unfold onWindow e shift liftCycle window
    rw [add_comm,← Nat.cast_add,← Int.natCast_emod,Int.toNat_natCast,hnat]
  refine ⟨E,?_,?_,?_,?_,?_⟩
  · exact fun f hf => sum_nonneg fun i _ => hf _
  · intro f g
    exact sum_add_distrib
  · intro v f
    exact (Finset.mul_sum _ _ _).symm
  · intro f
    have hs (i : ℕ) : shift 1 (e i) = e (i+1) := by
      funext j
      simp only [e,shift,Nat.cast_add,Nat.cast_one]
      rw [add_right_comm,add_assoc]
    simp only [E,hs]
    exact shift_sum (fun i => f (e i)) (fun i => by rw [he]) 1
  · intro g
    simp only [E,hw,eval_orbit]

theorem extend_flow {H : ℕ} (m : Flow H) (hm : Circulation m) :
    ∃ E : Law, Extension E m := by
  classical
  by_cases h : ∃ w, 0 < m w
  · obtain ⟨s,N,hN,hper,hpos⟩ := phase_support m hm h
    have hn := orbit_balanced s N H hper
    have hp : ∃ w, 0 < orbit s N H w := by
      refine ⟨window s 0 H, ?_⟩
      unfold orbit
      exact sum_pos' (fun _ _ => by split <;> norm_num)
        ⟨0,mem_range.mpr hN,by simp⟩
    have hsub (w : Windows H) (hw : 0 < orbit s N H w) : 0 < m w := by
      by_contra hh
      have hn' (i : ℕ) : window s i H ≠ w := by
        intro he
        exact hh (he ▸ hpos i)
      simp [orbit,hn'] at hw
    obtain ⟨d,hd,hc,hcard⟩ := peel m (orbit s N H) hm hn hp hsub
    obtain ⟨A,ap,aa,as',ah,ae⟩ := cycle_extension s hN H hper
    obtain ⟨B,bp,ba,bs,bh,be⟩ := extend_flow _ hc
    refine ⟨fun f => d*A f+B f, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun f hf => add_nonneg (mul_nonneg hd (ap f hf)) (bp f hf)
    · intro f g; dsimp only; rw [aa,ba]; ring
    · intro v f; dsimp only; rw [as',bs]; ring
    · intro f; dsimp only; rw [ah,bh]
    · intro g; dsimp only; rw [ae,be,eval_sub]; ring
  · have h0 (w : Windows H) : m w = 0 :=
      le_antisymm (not_lt.mp (fun hw => h ⟨w,hw⟩)) (hm.1 w)
    exact ⟨fun _ => 0,by simp [Extension,value,h0]⟩
termination_by (support m).card

def Admissible (d : ℕ) (a b : Bool) := bit b < d+bit a

theorem allowed_cases (d : ℕ) (a b : Bool) :
    Admissible d a b ↔
    (d=0 ∧ a=true ∧ b=false) ∨ (d=1 ∧ ¬(a=false ∧ b=true)) ∨ 2 ≤ d := by
  cases a <;> cases b <;> simp [Admissible,bit] <;> omega

def boundaryGap (E : Law) (d : ℕ) (a b : Bool) :=
  E (fun s => disagreement (boundary s 0 a) (boundary s d b))

theorem reindex {H : ℕ} {m : Flow H} {E : Law} (he : Extension E m)
    {h d : ℕ} (hh : h ≤ H) (a b : Bool) (hd : d+bit a=h+bit b) :
    boundaryGap E d a b = value m (fun w => point w h a b) := by
  obtain ⟨_,_,_,hs,hg⟩ := he
  have hshift (f : Sequence → ℝ) : E (fun s => f (shift (bit a) s)) = E f := by
    cases a
    · have he (s : Sequence) : shift 0 s = s := by funext j; simp [shift]
      simp [bit,he]
    · exact hs f
  unfold boundaryGap
  rw [← hshift, ← hg]
  simp only [boundary,shift,point,onWindow,Fin.val_zero,Nat.cast_zero,Nat.min_eq_left hh,
    sub_add_cancel]
  have hh' : (d:ℤ) - bit b + bit a = h := by omega
  simp only [hh']

theorem boundary_iff {H : ℕ} {m : Flow H} {E : Law} {α : ℝ}
    (he : Extension E m) (hc : Circulation m) (hα : 0 < α) (hH : 2/α < H) :
    FeasibleLP α m ↔ ∀ d a b, Admissible d a b → 0 < 2-α*d →
      2-α*d ≤ boundaryGap E d a b := by
  have hg (h d : ℕ) (a b : Bool) (h0 : d+bit a=h+bit b) : lag h a b = d := by
    have hr : (d:ℝ)+bit a=h+bit b := by exact_mod_cast h0
    unfold lag
    linarith
  constructor
  · intro hp d a b had hpos
    unfold Admissible at had
    let h := d+bit a-bit b
    have h0 : d+bit a=h+bit b := by unfold h; omega
    have h1 : 1 ≤ h := by omega
    have hd : d < H := by
      have hh : (d:ℝ) < H := by
        apply lt_trans _ hH
        rw [lt_div_iff₀ hα]
        linarith
      exact_mod_cast hh
    have hh : h ≤ H := by cases a <;> simp [bit] at h0 <;> omega
    rw [reindex he hh a b h0,← hg h d a b h0]
    exact hp.2 h h1 hh a b
  intro hbd
  refine ⟨hc,?_⟩
  intro h h1 hh a b
  let d := h+bit b-bit a
  have h0 : d+bit a=h+bit b := by unfold d; cases a <;> simp [bit]; omega
  rw [hg h d a b h0,← reindex he hh a b h0]
  by_cases hp : 0 < 2-α*d
  · exact hbd d a b (by unfold Admissible; omega) hp
  exact le_trans (le_of_not_gt hp) (he.1 _ (by
    intro s; unfold disagreement; split <;> norm_num))

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Weighted four-cut converses. The finite vertex weights are integers.
The phase weights of a circulation can be arbitrary nonnegative reals. -/
open Finset
namespace InfoTheory.PaperProofs.SymbolPairFCC

def volume (n : ℕ) (w : ℕ → ℕ) := ∑ i ∈ range n, w i

def crossMass (n : ℕ) (w : ℕ → ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, if i=j then 0 else w i*w j

def spanMass (n : ℕ) (w : ℕ → ℕ) (a : ℕ → Bool) :=
  ∑ i ∈ range n, ∑ j ∈ range n, w i*w j*Nat.dist (i+bit (a i)) (j+bit (a j))

def cut (n : ℕ) (w : ℕ → ℕ) (f : ℕ → Color) :=
  ∑ i ∈ range n, ∑ j ∈ range n, if f i = f j then 0 else w i*w j

theorem cut_bound (n q : ℕ) (w : ℕ → ℕ) (f : ℕ → Color) :
    cut n w f + (2*q+1)*volume n w ≤ volume n w ^ 2 + 4*(q*(q+1)) := by
  let v (c : Color) (i : ℕ) := if f i=c then w i else 0
  let m (c : Color) := ∑ i ∈ range n, v c i
  have hw : ∑ c, m c = volume n w := by
    unfold m
    rw [sum_comm]
    simp [v, volume]
  have hs : cut n w f + ∑ c, m c ^ 2 = volume n w ^ 2 := by
    have h (i j : ℕ) : (if f i=f j then 0 else w i*w j) +
        (∑ c, v c i * v c j) = w i*w j := by
      simp only [v, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
      by_cases he : f i=f j <;> simp [he, Ne.symm]
    have hh (c : Color) : m c ^ 2 = ∑ i ∈ range n, ∑ j ∈ range n, v c i*v c j := by
      rw [sq]
      simp only [m, Finset.sum_mul, Finset.mul_sum]
      exact sum_comm
    unfold cut
    simp_rw [hh]
    rw [sum_comm (s := univ),← sum_add_distrib]
    rw [volume, sq, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := univ),← sum_add_distrib, Finset.mul_sum]
    exact sum_congr rfl fun j _ => h i j
  have hb (x : ℕ) : (2*q+1)*x ≤ x^2 + q*(q+1) := by
    rcases le_or_gt x q with h|h
    · nlinarith
    · nlinarith
  have h := Finset.sum_le_sum (s := univ) (fun c _ => hb (m c))
  rw [← Finset.mul_sum, hw, sum_add_distrib, sum_const, card_univ,
      show Fintype.card Color=4 by decide, smul_eq_mul] at h
  omega

theorem pair_payout {H n : ℕ} {α : ℝ} {m : Flow H} {L : Atoms}
    (hm : FeasibleLP α m) (hl : Realizes L m) (hn : n ≤ H) (a : ℕ → Bool)
    (i j : ℕ) (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    2 - α * Nat.dist (i+bit (a i)) (j+bit (a j)) ≤
      payout L (fun s => mismatch s i j (a i) (a j)) := by
  have hp (u v : ℕ) (huv : u < v) (hv : v < n) :
      2 - α * Nat.dist (u+bit (a u)) (v+bit (a v)) ≤
        payout L (fun s => mismatch s u v (a u) (a v)) := by
    have h := hm.2 (v-u) (by omega) (by omega) (a u) (a v)
    have he := hl.2 u (fun w => point w (v-u) (a u) (a v))
    have hl' : (Nat.dist (u+bit (a u)) (v+bit (a v)):ℝ) = lag (v-u) (a u) (a v) := by
      have hs : u+bit (a u) ≤ v+bit (a v) := by cases a u <;> simp [bit] <;> omega
      rw [Nat.dist_eq_sub_of_le hs,Nat.cast_sub hs,lag,Nat.cast_sub huv.le]
      push_cast
      ring
    rw [hl']
    apply h.trans
    rw [← he]
    simp only [point,window,Fin.val_zero,Nat.add_zero,Nat.min_eq_left (show v-u ≤ H by omega),
      Nat.add_sub_cancel' huv.le,mismatch]
    exact le_rfl
  rcases lt_or_gt_of_ne hne with hij|hij
  · exact hp i j hij hj
  have he (s : Phase) : mismatch s i j (a i) (a j) = mismatch s j i (a j) (a i) := by
    unfold mismatch disagreement
    grind
  simp_rw [he]
  rw [Nat.dist_comm]
  exact hp j i hij hi

theorem payout_add (L : Atoms) (f g : Phase → ℝ) :
    payout L (fun s => f s + g s) = payout L f + payout L g := by
  induction L with
  | nil => simp [payout]
  | cons p L ih =>
    simp only [payout, List.map_cons,List.sum_cons] at *
    linarith

theorem payout_mul (L : Atoms) (r : ℝ) (f : Phase → ℝ) :
    payout L (fun s => r*f s) = r * payout L f := by
  induction L with
  | nil => simp [payout]
  | cons p L ih =>
    simp only [payout, List.map_cons,List.sum_cons] at *
    linarith

theorem payout_sum (L : Atoms) (n : ℕ) (f : ℕ → Phase → ℝ) :
    payout L (fun s => ∑ i ∈ range n, f i s) = ∑ i ∈ range n, payout L (f i) := by
  induction n with
  | zero =>
    simp only [sum_range_zero]
    induction L <;> simp_all [payout]
  | succ n ih =>
    simp only [sum_range_succ,payout_add,ih]

theorem payout_mono (L : Atoms) (hl : ∀ p ∈ L, 0 ≤ p.2)
    (f g : Phase → ℝ) (h : ∀ s, f s ≤ g s) : payout L f ≤ payout L g := by
  induction L with
  | nil => simp [payout]
  | cons p L ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h p.1) (hl p (by simp)))
      (ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)))

theorem mass_compare {H n : ℕ} {α : ℝ} {m : Flow H} {L : Atoms}
    (hm : FeasibleLP α m) (hl : Realizes L m) (hn : n ≤ H)
    (w : ℕ → ℕ) (a : ℕ → Bool) :
    2 * (crossMass n w:ℝ) - α * spanMass n w a ≤
      payout L (fun s => cut n w (fun i => s i (a i))) := by
  let c (i j : ℕ) := (if i=j then 0 else w i*w j)
  have hcut (s : Phase) :
      (cut n w (fun i => s i (a i)):ℝ) =
      ∑ i ∈ range n, ∑ j ∈ range n,
        (c i j:ℝ)*mismatch s i j (a i) (a j) := by
    unfold cut
    push_cast
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : i=j
    · subst j; simp [mismatch,disagreement,c]
    simp only [c, hi, ite_false,mismatch,disagreement]
    split <;> simp
  simp_rw [hcut]
  unfold crossMass spanMass
  push_cast
  simp only [Finset.mul_sum, ← sum_sub_distrib,payout_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rw [payout_mul]
  by_cases he : i=j
  · subst j; simp [c]
  have h := pair_payout hm hl hn a i j (mem_range.mp hi) (mem_range.mp hj) he
  have hu := mul_le_mul_of_nonneg_left h (show 0 ≤ (w i:ℝ)*w j by positivity)
  simp [c,he]
  linarith

theorem cut_converse {α : ℝ} (hα : 0 < α) (n q K : ℕ) (w : ℕ → ℕ) (a : ℕ → Bool)
    (hK : volume n w ^ 2 + 4*(q*(q+1)) ≤ K + (2*q+1)*volume n w) :
    2 * (crossMass n w:ℝ) - α * spanMass n w a ≤ K * cp α := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/α)
  let H := max N n
  have hH : 2/α < H := hN.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  obtain ⟨m,hm,he⟩ := optimum_attained H hα.le
  obtain ⟨L,hl⟩ := decompose m hm.1
  rw [cp_eq hα hH,← he,← hl.2 0 (fun _ => 1),← payout_mul]
  apply (mass_compare hm hl (le_max_right N n) w a).trans
  apply payout_mono L hl.1
  intro s
  simp only [mul_one]
  have h := cut_bound n q w (fun i => s i (a i))
  exact Nat.cast_le.mpr (by omega)

def side (n i : ℕ) := decide (i<n)
def heavy (i : ℕ) := if 3 ≤ i ∧ i < 11 then 2 else 1

theorem cp_two {α : ℝ} (hα : 0 < α) : 2 ≤ cp α := by
  have h := cut_converse hα 2 0 2 (fun _ => 1) (side 1) (by decide +kernel)
  rw [show crossMass 2 (fun _ => 1) = 2 by decide +kernel,
    show spanMass 2 (fun _ => 1) (side 1) = 0 by decide +kernel] at h
  push_cast at h
  linarith
theorem cp_first {α : ℝ} (hα : 0 < α) : 30/13 - 2*α ≤ cp α := by
  have h := cut_converse hα 6 1 26 (fun _ => 1) (side 3) (by decide +kernel)
  rw [show crossMass 6 (fun _ => 1) = 30 by decide +kernel,
    show spanMass 6 (fun _ => 1) (side 3) = 52 by decide +kernel] at h
  push_cast at h
  linarith
theorem cp_second {α : ℝ} (hα : 0 < α) : (90-140*α)/37 ≤ cp α := by
  have h := cut_converse hα 10 2 74 (fun _ => 1) (side 5) (by decide +kernel)
  rw [show crossMass 10 (fun _ => 1) = 90 by decide +kernel,
    show spanMass 10 (fun _ => 1) (side 5) = 280 by decide +kernel] at h
  push_cast at h
  linarith
theorem cp_fourteen {α : ℝ} (hα : 0 < α) : (446-850*α)/181 ≤ cp α := by
  have h := cut_converse hα 14 5 362 heavy (side 7) (by decide +kernel)
  rw [show crossMass 14 heavy = 446 by decide +kernel,
    show spanMass 14 heavy (side 7) = 1700 by decide +kernel] at h
  push_cast at h
  linarith

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Rational certificates. Each column is written least significant digit
first in base four, in endpoint coordinates (Bᵢ,Aᵢ₊₁). The integer weight
counts copies of each shift, with common denominator D. -/
open Finset
namespace InfoTheory.PaperProofs.SymbolPairFCC

structure Wheel where
  n : ℕ
  weight : ℕ
  left : ℕ
  right : ℕ

def Wheel.digit (w : Wheel) (i : ℕ) (a : Bool) :=
  ((if a then w.right else w.left) >>> (2*(i%w.n)))%4

def Wheel.phase (w : Wheel) : Phase := fun i a => color (w.digit i a)
def Wheel.score (w : Wheel) (h : ℕ) (a b : Bool) :=
  w.weight*((List.range w.n).map fun i =>
    if w.digit i a = w.digit (i+h) b then (0:ℕ) else 1).sum
def totalMass (L : List Wheel) := (L.map fun w => w.weight*w.n).sum
def totalScore (L : List Wheel) (h : ℕ) (a b : Bool) := (L.map fun w => w.score h a b).sum

abbrev Accurate (L : List Wheel) (H D A C : ℕ) :=
  totalMass L = C ∧ ∀ i : Fin H, ∀ a b : Bool,
    2*D + A*bit a ≤ A*(i.val+1+bit b) + totalScore L (i.val+1) a b

theorem digit_score (w : Wheel) (i h : ℕ) (a b : Bool) :
    disagreement (w.phase i a) (w.phase (i+h) b) =
      ((if w.digit i a = w.digit (i+h) b then (0:ℕ) else 1):ℝ) := by
  have hx : w.digit i a < 4 := Nat.mod_lt _ (by decide)
  have hy : w.digit (i+h) b < 4 := Nat.mod_lt _ (by decide)
  unfold disagreement Wheel.phase color
  simp only [Prod.mk.injEq, decide_eq_decide]
  split <;> split <;> norm_num
  all_goals omega

theorem wheel_flow (L : List Wheel) (H D : ℕ) :
    ∃ m : Flow H, Circulation m ∧ value m (fun _ => 1) = totalMass L / (D:ℝ) ∧
      ∀ h ≤ H, ∀ a b, value m (fun w => point w h a b) = totalScore L h a b / (D:ℝ) := by
  induction L with
  | nil =>
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩ <;>
      simp [Circulation, Balanced, value, totalMass, totalScore]
  | cons w L ih =>
    obtain ⟨m,hm,hc,hs⟩ := ih
    have ho := orbit_balanced w.phase w.n H (fun i => by
      funext a; simp [Wheel.phase, Wheel.digit])
    let k := w.weight / (D:ℝ)
    let M : Flow H := fun x => k * orbit w.phase w.n H x + m x
    have hv (g : Windows H → ℝ) :
        value M g = k * value (orbit w.phase w.n H) g + value m g := by
      simp only [M,value, add_mul, sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine ⟨M, ⟨fun x => add_nonneg (mul_nonneg (by unfold k; positivity) (ho.1 x)) (hm.1 x),
      fun g => ?_⟩, ?_, ?_⟩
    · rw [hv, hv, ho.2 g, hm.2 g]
    · rw [hv, hc, eval_orbit]
      simp [totalMass,k]
      ring
    · intro h hh a b
      rw [hv, hs h hh, eval_orbit]
      simp only [point,window,Fin.val_zero,Nat.add_zero,min_eq_left hh,digit_score]
      have ht : (List.range w.n).toFinset = range w.n := by ext; simp
      rw [← ht, List.sum_toFinset _ List.nodup_range]
      simp [totalScore,Wheel.score,k,Function.comp_def]
      ring

theorem wheel_bound {L : List Wheel} {H D A C : ℕ} {α B : ℝ}
    (h : Accurate L H D A C) (hd : 0 < D) (ha : 0 < α) (hh : 2/α < H)
    (he : α = A/(D:ℝ)) (hc : B = C/(D:ℝ)) : cp α ≤ B := by
  obtain ⟨m,hm,hc',hs⟩ := wheel_flow L H D
  rw [cp_eq ha hh]
  refine optimal ⟨m,⟨hm,?_⟩,by rw [hc',h.1,hc]⟩
  intro n hn hn' a b
  have ht := h.2 ⟨n-1, by omega⟩ a b
  simp only [Nat.sub_add_cancel hn] at ht
  have ht' : 2*(D:ℝ) + A*(bit a:ℝ) ≤ A*((n:ℝ)+bit b) + totalScore L n a b := by
    exact_mod_cast ht
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  rw [hs n hn' a b, he]
  unfold lag
  field_simp
  linarith

def wheels14 : List Wheel :=
  [⟨4, 1, 57, 57⟩,
   ⟨7, 2, 1765, 3812⟩,
   ⟨8, 1, 14025, 14025⟩]

set_option maxHeartbeats 3000000 in
theorem check14 : Accurate wheels14 14 13 2 26 := by decide +kernel

def wheels30 : List Wheel :=
  [⟨4, 63, 57, 57⟩,
   ⟨8, 225, 56457, 56457⟩,
   ⟨16, 328, 3191991060, 3191991060⟩,
   ⟨2, 18, 13, 8⟩,
   ⟨10, 34, 454889, 323689⟩,
   ⟨20, 50, 598205129001, 890258432301⟩,
   ⟨10, 104, 730165, 730358⟩,
   ⟨9, 52, 121209, 51256⟩,
   ⟨52, 10, 4935521340892516440142973819337, 4935443969638908182422725384393⟩,
   ⟨28, 244, 16684856064948681, 16684856064948681⟩,
   ⟨40, 19, 1187422276103538846255225, 945696218604390806837625⟩,
   ⟨84, 11, 46098892442641671278476482506903685195460496915229, 68015618481831278984310520956248244716302048749849⟩]

set_option maxHeartbeats 3000000 in
theorem check30 : Accurate wheels30 30 8866 620 19220 := by decide +kernel

def wheels54 : List Wheel :=
  [⟨12, 5559924555400374, 5931261, 6947829⟩,
   ⟨8, 48410879441054613, 50745, 50745⟩,
   ⟨12, 30948997682022436, 11678841, 11678841⟩,
   ⟨12, 3083591243574936, 13776777, 13776777⟩,
   ⟨16, 12093966141742230, 1815516105, 1815516105⟩,
   ⟨9, 1094784834340056, 18669, 215277⟩,
   ⟨18, 1399785586158150, 32081042595, 32080780448⟩,
   ⟨18, 242628048844908, 63893125441, 63926679937⟩,
   ⟨32, 19017771031537137, 16000837527566758305, 16000837527566758305⟩,
   ⟨27, 2508719496254936, 8039256190583973, 17046438265390245⟩,
   ⟨27, 2882376455676036, 6338338035776655, 6338406755515533⟩,
   ⟨24, 24928859101464, 188403404632252, 110346783094454⟩,
   ⟨12, 862005016990320, 13055705, 12727945⟩,
   ⟨28, 573121627299780, 52793605180551833, 34917472484906641⟩,
   ⟨28, 1303028337250386, 19870012659560509, 28868282375402222⟩,
   ⟨18, 40639223619856, 49981484280, 40048651608⟩,
   ⟨14, 245370484467612, 263356725, 195072381⟩,
   ⟨16, 705387738253224, 2368810425, 221359545⟩,
   ⟨18, 38818750675840, 8328862815, 12388036206⟩,
   ⟨24, 272342841414675, 34530142492755, 52384119151455⟩,
   ⟨18, 594581294031052, 56121465309, 9139104975⟩,
   ⟨24, 494437875003309, 42098706553995, 113583869532315⟩,
   ⟨8, 4131360093637626, 41205, 26685⟩,
   ⟨20, 401484449379096, 1057411341525, 249151905750⟩,
   ⟨20, 1260458088134250, 652654051500, 374568815775⟩,
   ⟨16, 826518899678844, 2660185125, 3188659365⟩,
   ⟨16, 428936867132916, 1511321790, 1478292150⟩,
   ⟨24, 1484942327394618, 243204484903608, 102402634944948⟩,
   ⟨14, 7731229714490052, 125936121, 58831353⟩,
   ⟨14, 7081424237971116, 116712492, 116696109⟩,
   ⟨24, 784635307956858, 273933852051129, 124400480913084⟩,
   ⟨24, 382519221836082, 68798627190861, 121574674667631⟩]

set_option maxHeartbeats 3000000 in
theorem check54 : Accurate wheels54 54 1012540558293303624 38943867626665524 2315581318342274400 := by decide +kernel

def turan (k : ℕ) (x : ℝ) :=
  (2*(8*(k:ℝ)^2 + 6*k + 1) - 2/3*k*(2*k+1:ℝ)*(8*k+5:ℝ)*x) / (6*(k:ℝ)^2+6*k+1)

theorem upper_segment {x y z : ℝ} (hx : 0 < x) (hy : x < y)
    (hz : x ≤ z) (hz' : z ≤ y) :
    (y-x)*cp z ≤ (y-z)*cp x + (z-x)*cp y := by
  have hd := sub_pos.mpr hy
  have he : (y-z)/(y-x)+(z-x)/(y-x) = 1 := by field_simp; ring
  have hh := cp_convex.2 (show x ∈ Set.Ioi 0 from hx) (show y ∈ Set.Ioi 0 from hx.trans hy)
    (div_nonneg (sub_nonneg.mpr hz') hd.le) (div_nonneg (sub_nonneg.mpr hz) hd.le) he
  simp only [smul_eq_mul] at hh
  rw [show (y-z)/(y-x)*x + (z-x)/(y-x)*y = z by field_simp; ring] at hh
  field_simp at hh
  linarith

theorem first_node : cp (2/13) ≤ 2 := by
  apply wheel_bound check14 <;> norm_num

theorem next_node : cp (10/143) ≤ 310/143 := by
  apply wheel_bound check30 <;> norm_num

theorem last_node : cp (1/26) ≤ 1100/481 := by
  apply wheel_bound check54 <;> norm_num

theorem flat {α : ℝ} (h : 2/13 ≤ α) : cp α = 2 := by
  exact le_antisymm ((cp_mono (by norm_num : (0:ℝ) < 2/13) h).trans first_node)
    (cp_two (by linarith))

theorem facet1 {α : ℝ} (h : 10/143 ≤ α) (h' : α ≤ 2/13) :
    cp α = 30/13 - 2*α := by
  apply le_antisymm _ (cp_first (by linarith))
  linarith [upper_segment (by norm_num) (by norm_num) h h',
    mul_le_mul_of_nonneg_left next_node (sub_nonneg.mpr h'),
    mul_le_mul_of_nonneg_left first_node (sub_nonneg.mpr h)]

theorem critical :
    IsLeast {α : ℝ | 0 < α ∧ cp α = 2} (2/13) ∧
    HasDerivWithinAt cp (-2) (Set.Iic (2/13)) (2/13) ∧
    IsLeast {α : ℝ | 0 < α ∧ cp α = 30/13 - 2*α} (10/143) ∧
    cp (10/143) = 310/143 := by
  have e := facet1 (α := 10/143) le_rfl (by norm_num)
  refine ⟨⟨⟨by norm_num,flat le_rfl⟩,?_⟩, ?_, ⟨⟨by norm_num,e⟩,?_⟩,by linarith⟩
  · rintro x ⟨hx,he⟩
    linarith [cp_first hx]
  · have hd : HasDerivAt (fun x : ℝ => 30/13 - 2*x) (-2) (2/13) := by
      simpa using (((hasDerivAt_id' ((2:ℝ)/13)).const_mul 2).const_sub (30/13))
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ Set.self_mem_Iic
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (10:ℝ)/143 < 2/13))]
      with x hx hx'
    exact facet1 (le_of_lt hx') hx
  · rintro x ⟨hx,he⟩
    linarith [cp_second hx]

theorem facet2 {α : ℝ} (h : 1/26 ≤ α) (h' : α ≤ 10/143) :
    cp α = (90 - 140*α)/37 := by
  apply le_antisymm _ (cp_second (by linarith))
  linarith [upper_segment (by norm_num) (by norm_num) h h',
    mul_le_mul_of_nonneg_left last_node (sub_nonneg.mpr h'),
    mul_le_mul_of_nonneg_left next_node (sub_nonneg.mpr h)]

theorem crossover :
    cp (82/2401) ≥ 1001146/434581 ∧ (1001146:ℝ)/434581 > 790/343 ∧
    turan 2 (82/2401) = 790/343 ∧ turan 3 (82/2401) = 790/343 ∧
    (⨆ k, turan k (82/2401)) = 790/343 := by
  have he : turan 2 (82/2401) = 790/343 := by norm_num [turan]
  refine ⟨by linarith [cp_fourteen (α := 82/2401) (by norm_num)], by norm_num, he,
    by norm_num [turan], ?_⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨2,he⟩,?_⟩
  rintro _ ⟨k,rfl⟩
  have h : 0 ≤ ((k:ℝ)-2)*(k-3:ℝ) := by
    rcases (show k ≤ 2 ∨ 3 ≤ k by omega) with h | h
    · have : (k:ℝ) ≤ 2 := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : (3:ℝ) ≤ k := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  unfold turan
  apply (div_le_iff₀ (by positivity)).2
  linarith [mul_nonneg h (show 0 ≤ 656*(k:ℝ)+91 by positivity)]

def leftEnd := sInf {α : ℝ | 0 < α ∧ cp α = (90 - 140*α)/37}

theorem bracket : 106/3055 ≤ leftEnd ∧ leftEnd ≤ 1/26 ∧
    0.034697 < leftEnd ∧ leftEnd < 0.038462 := by
  have he : (1:ℝ)/26 ∈ {α : ℝ | 0 < α ∧ cp α = (90 - 140*α)/37} :=
    ⟨by norm_num,facet2 le_rfl (by norm_num)⟩
  have hb : 106/3055 ≤ leftEnd := by
    apply le_csInf ⟨_,he⟩
    rintro x ⟨hx,he'⟩
    linarith [cp_fourteen hx]
  have hu : leftEnd ≤ 1/26 := csInf_le ⟨0,fun _ hx => hx.1.le⟩ he
  exact ⟨hb,hu,by linarith,by linarith⟩

end InfoTheory.PaperProofs.SymbolPairFCC
end
