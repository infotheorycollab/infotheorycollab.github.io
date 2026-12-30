module
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Cosine
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Flow
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

section
/-! Interpolation of an endpoint circulation inside the bins. We leave
a zero after each block, allowing us to count each block separately. -/
open Finset
namespace InfoTheory.PaperProofs.SymbolPairFCC

def mix (y z : ℝ) (d : Bool → Bool → ℝ) :=
  min y z*d true true + (y-min y z)*d true false +
    (z-min y z)*d false true + (1-max y z)*d false false

def mismatch (s : Phase) (i j : ℕ) (a b : Bool) :=
  disagreement (s i a) (s j b)

theorem bit_mismatch (s : Phase) (i j y z : ℕ) :
    (distinctAt s i j y z : ℝ) = mismatch s i j (decide (0<y)) (decide (0<z)) := by
  have he (a b : Color) : (bit (a != b):ℝ) = disagreement a b := by
    by_cases h : a=b
    · simp [disagreement,h,bit]
    · rw [show (a != b) = true by exact bne_iff_ne.mpr h]
      simp [disagreement,h,bit]
  exact he _ _

theorem exact_hits (s : Phase) (i j n y z : ℕ) (hy : y ≤ n) (hz : z ≤ n) :
    (hits s i j n y z : ℝ) =
      (min y z:ℕ)*mismatch s i j true true +
      ((y:ℝ) - min (y:ℝ) z)*mismatch s i j true false +
      ((z:ℝ) - min (y:ℝ) z)*mismatch s i j false true +
      ((n:ℝ) - max (y:ℝ) z)*mismatch s i j false false := by
  induction n generalizing y z with
  | zero =>
    have : y=0 := by omega
    have : z=0 := by omega
    subst y z
    simp [hits]
  | succ n ih =>
    rw [hits, Nat.cast_add, bit_mismatch, ih (y-1) (z-1) (by omega) (by omega)]
    have hp (k : ℕ) : (0:ℝ) ≤ k+1 := by positivity
    cases y <;> cases z <;>
      simp [Nat.cast_min, min_add_add_right, max_add_add_right, Nat.cast_nonneg, hp] <;> ring

def countBits (v : ℝ) := ⌊v⌋₊+1
def cutoff (v y : ℝ) := ⌊v*y⌋₊

theorem rounded_hits (s : Phase) (i j : ℕ) {v y z : ℝ} (hv : 0 ≤ v)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    v*mix y z (mismatch s i j) ≤
      hits s i j (countBits v) (cutoff v y) (cutoff v z) + (3:ℝ) := by
  have hc (u : ℝ) (hu : 0 ≤ u) :
      ↑(cutoff v u) ≤ v*u ∧ v*u ≤ (cutoff v u:ℝ)+1 :=
    ⟨Nat.floor_le (mul_nonneg hv hu), (Nat.lt_floor_add_one _).le⟩
  have hm (u w : ℝ) (h : u ≤ w) : cutoff v u ≤ cutoff v w :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left h hv)
  have he (u : ℝ) (h : u ≤ 1) : cutoff v u ≤ countBits v :=
    le_trans (hm u 1 h) (by simp [cutoff,countBits])
  have hlo : min (cutoff v y) (cutoff v z) = cutoff v (min y z) := by
    rcases le_total y z with h|h
    · rw [min_eq_left h,min_eq_left (hm _ _ h)]
    · rw [min_eq_right h,min_eq_right (hm _ _ h)]
  have hhi : max (cutoff v y) (cutoff v z) = cutoff v (max y z) := by
    rcases le_total y z with h|h
    · rw [max_eq_right h,max_eq_right (hm _ _ h)]
    · rw [max_eq_left h,max_eq_left (hm _ _ h)]
  have hn : v ≤ (countBits v:ℝ) := by
    simpa [countBits] using (Nat.lt_floor_add_one v).le
  have hb (a b : Bool) : 0 ≤ mismatch s i j a b ∧ mismatch s i j a b ≤ 1 := by
    unfold mismatch disagreement
    split <;> norm_num
  have aux (x y : ℝ) (d : ℝ) (hd : 0 ≤ d ∧ d ≤ 1) (h : x ≤ y+1) :
      x*d ≤ y*d + 1 := by nlinarith [mul_le_mul_of_nonneg_right h hd.1]
  rw [exact_hits _ _ _ _ _ _ (he y hy') (he z hz'), ← Nat.cast_min, ← Nat.cast_max,
    hlo, hhi]
  have hl := hc _ (le_min hy hz)
  have hu := hc _ (le_max_of_le_left hy : 0 ≤ max y z)
  have h1 := aux _ _ _ (hb true true) hl.2
  have h2 := aux (v*(y-min y z)) ((cutoff v y:ℝ) - cutoff v (min y z)) _
    (hb true false) (by linarith [hc y hy])
  have h3 := aux (v*(z-min y z)) ((cutoff v z:ℝ) - cutoff v (min y z)) _
    (hb false true) (by linarith [hc z hz])
  have h4 := mul_le_mul_of_nonneg_right
    (show v*(1-max y z) ≤ (countBits v:ℝ)-cutoff v (max y z) by linarith)
    (hb false false).1
  unfold mix
  linarith only [h1,h2,h3,h4]

def stream (t i : ℕ) (y : ℝ) : Atoms → Word
  | [] => []
  | (s,w) :: L =>
    tape s i (countBits (t*w)) (cutoff (t*w) y) false ++ false :: stream t i y L

def budget (t : ℕ) (L : Atoms) :=
  (L.map fun p => countBits (t*p.2) + 1).sum

theorem stream_length (t i : ℕ) (y : ℝ) (L : Atoms) :
    (stream t i y L).length = budget t L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨s,w⟩
    rw [stream, List.length_append, List.length_cons, tape_length, ih]
    simp [budget, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem budget_bound (t : ℕ) (L : Atoms) (h : ∀ p ∈ L, 0 ≤ p.2) :
    (budget t L : ℝ) ≤ t * payout L (fun _ => 1) + 2*L.length := by
  induction L with
  | nil => simp [budget,payout]
  | cons p L ih =>
    rcases p with ⟨s,w⟩
    have hw : 0 ≤ w := h (s,w) (by simp)
    specialize ih (fun p hp => h _ (List.mem_cons_of_mem _ hp))
    have hh := Nat.floor_le (show 0 ≤ (t:ℝ)*w by positivity)
    simp only [budget,payout,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one,countBits,mul_one] at *
    linarith

theorem stream_bound (t i j : ℕ) {y z : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (L : Atoms) (h : ∀ p ∈ L, 0 ≤ p.2) :
    t * payout L (fun s => mix y z (mismatch s i j)) ≤
      (walk false (diff (stream t i y L) (stream t j z L)):ℝ) + 6*L.length := by
  induction L with
  | nil => simp [stream,diff,walk,payout]
  | cons p L ih =>
    rcases p with ⟨s,w⟩
    have hw : 0 ≤ w := h (s,w) (by simp)
    specialize ih (fun p hp => h _ (List.mem_cons_of_mem _ hp))
    let v := (t:ℝ)*w
    have hv : 0 ≤ v := by unfold v; positivity
    have h1 := rounded_hits s i j hv hy hy' hz hz'
    have h2 := path_bound s (countBits v) i j (cutoff v y) (cutoff v z) false
      (by unfold countBits; omega)
    have hl (u : ℕ) : loss (countBits v) u ≤ 1 := by unfold loss; split <;> omega
    have h3 : (hits s i j (countBits v) (cutoff v y) (cutoff v z):ℝ) ≤
        3 + path false (diff (tape s i (countBits v) (cutoff v y) false)
          (tape s j (countBits v) (cutoff v z) false)) false := by
      have := hl (cutoff v y)
      have := hl (cutoff v z)
      exact_mod_cast (show hits s i j (countBits v) (cutoff v y) (cutoff v z) ≤
        3 + path false (diff (tape s i (countBits v) (cutoff v y) false)
          (tape s j (countBits v) (cutoff v z) false)) false from by omega)
    rw [stream, stream, diff_append (by rw [tape_length,tape_length]), diff,
      show (false != false) = false by rfl, walk_bridge]
    simp only [payout,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
    unfold v at h1 h3
    linarith only [h1,h3,ih]

theorem payout_mix (L : Atoms) (i j : ℕ) (y z : ℝ) :
    payout L (fun s => mix y z (mismatch s i j)) =
      mix y z (fun a b => payout L (fun s => mismatch s i j a b)) := by
  induction L with
  | nil => simp [payout,mix]
  | cons p L ih =>
    simp only [payout,List.map_cons,List.sum_cons,mix] at ih ⊢
    linarith

theorem mix_mono {y z : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    {d e : Bool → Bool → ℝ} (h : ∀ a b, d a b ≤ e a b) :
    mix y z d ≤ mix y z e := by
  unfold mix
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h _ _) (le_min hy hz))
    (mul_le_mul_of_nonneg_left (h _ _) (sub_nonneg.mpr (min_le_left _ _))))
    (mul_le_mul_of_nonneg_left (h _ _) (sub_nonneg.mpr (min_le_right _ _))))
    (mul_le_mul_of_nonneg_left (h _ _) (sub_nonneg.mpr (max_le hy' hz')))

theorem mix_linear (h : ℕ) (α y z : ℝ) :
    mix y z (fun a b => 2-α*lag h a b) = 2-α*(h+z-y) := by
  unfold mix lag
  rcases le_total y z with h|h
  · rw [min_eq_left h,max_eq_right h]
    simp only [bit,Nat.cast_one,Nat.cast_zero]
    ring
  · rw [min_eq_right h,max_eq_left h]
    simp only [bit,Nat.cast_one,Nat.cast_zero]
    ring

theorem flow_stream {H t i h : ℕ} {α y z : ℝ} {L : Atoms} {m : Flow H}
    (hl : Realizes L m) (hm : FeasibleLP α m)
    (hh : 1 ≤ h) (hh' : h ≤ H) (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (t:ℝ)*(2-α*(h+z-y)) ≤
      (walk false (diff (stream t i y L) (stream t (i+h) z L)):ℝ) + 6*L.length := by
  apply le_trans _ (stream_bound t i (i+h) hy hy' hz hz' L hl.1)
  rw [payout_mix, ← mix_linear]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mix_mono hy hy' hz hz'
  intro a b
  have he := hl.2 i (fun w => point w h a b)
  simp only [point,window,Fin.val_zero,Nat.add_zero,Nat.min_eq_left hh'] at he
  apply (hm.2 h hh hh' a b).trans
  simpa only [point, mismatch, Nat.min_eq_left hh'] using he.ge

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! From an endpoint witness to a systematic encoder at every message length.
The auxiliary unary marker costs a constant depending on the horizon. -/
namespace InfoTheory.PaperProofs.SymbolPairFCC

def mark (K i : ℕ) := List.replicate (i%K) true ++ zeros (K-i%K)

theorem mark_info {K : ℕ} (hK : 0 < K) (i : ℕ) :
    (mark K i).length = K ∧ ones (mark K i) = i%K := by
  have hr (n : ℕ) (b : Bool) : ones (List.replicate n b) = n * bit b := by
    induction n with
    | zero => simp [ones]
    | succ n ih => rw [List.replicate_succ, ones, ih, Nat.succ_mul, Nat.add_comm]
  have := Nat.mod_lt i hK
  rw [mark, ones_append, hr, hr]
  simp [bit, zeros]
  omega

theorem mark_ne {i h K : ℕ} (hh : 1 ≤ h) (hh' : h < K) :
    mark K i ≠ mark K (i+h) := by
  intro he
  have hK : 0 < K := by omega
  have h0 := congrArg ones he
  rw [(mark_info hK _).2, (mark_info hK _).2] at h0
  have ha := Nat.mod_add_div i K
  have hb := Nat.mod_add_div (i+h) K
  have h1 : i/K < (i+h)/K := by
    apply Nat.lt_of_not_ge
    intro hn
    have := Nat.mul_le_mul_left K hn
    omega
  have hh2 := Nat.mul_le_mul_left K (show i/K+1 ≤ (i+h)/K from h1)
  rw [Nat.mul_add, Nat.mul_one] at hh2
  omega

def marked (K N i : ℕ) (x : Word) :=
  false :: (copies (mark K i) N ++ false :: x)

theorem marked_length {K : ℕ} (hK : 0 < K) (N i : ℕ) (x : Word) :
    (marked K N i x).length = K*N + 2 + x.length := by
  rw [marked,List.length_cons,List.length_append,copies_len,(mark_info hK _).1,List.length_cons]
  omega

theorem marked_score {K i h : ℕ} (hh : 1 ≤ h) (hh' : h < K) (N : ℕ) (x y : Word) :
    N + walk false (diff x y) ≤ credit (diff (marked K N i x) (marked K N (i+h) y)) := by
  have hp : 0 < K := by omega
  have he := ((mark_info hp i).1.trans (mark_info hp (i+h)).1.symm)
  have hl : (copies (mark K i) N).length = (copies (mark K (i+h)) N).length := by
    rw [copies_len,copies_len,he]
  have hc := copies_ones he (mark_ne hh hh') N
  have hs := (path_rigidity false false
    (diff (copies (mark K i) N) (copies (mark K (i+h)) N))).1
  rw [marked, marked, diff, diff_append hl, diff, credit,
    show (false != false) = false from rfl, walk_bridge]
  omega

theorem marked_upper {K N t T B k : ℕ} (hk : 2 ≤ k) (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hfar : 2*t ≤ (K-1)*T) (p : ℕ → ℕ → Word) (hp : ∀ i u, (p i u).length = B)
    (hnear : ∀ i h u v, 1 ≤ h → h < K → u < T → v < T →
      2*t+1+u ≤ h*T+v+N+walk false (diff (p i u) (p (i+h) v))) :
    redundancy k t T ≤ K*N + 2 + B := by
  apply minimum_le
  apply ordered_feasible (fun x => marked K N (wt x/T) (p (wt x/T) (wt x%T)))
  · intro x
    rw [marked_length hK, hp]
  intro x y hx hy hxy
  have he := hx.trans hy.symm
  rw [dist_append he]
  apply Nat.le_trans _ (credit_le _ _ (by rw [diff_len he]; omega))
  let i := wt x/T
  let d := wt y/T-i
  have hd : wt y/T=i+d := by unfold d i; omega
  have hd1 : 1 ≤ d := by unfold d i; omega
  change 2*t+1 ≤ dpair x y + credit (diff (marked K N i (p i (wt x%T)))
    (marked K N (wt y/T) (p (wt y/T) (wt y%T))))
  rw [hd]
  by_cases hd2 : d < K
  · have hs := marked_score (i := i) hd1 hd2 N (p i (wt x%T)) (p (i+d) (wt y%T))
    have hg := hnear i d _ _ hd1 hd2 (Nat.mod_lt (wt x) hT) (Nat.mod_lt (wt y) hT)
    have hx' := Nat.mod_add_div (wt x) T
    have hy' := Nat.mod_add_div (wt y) T
    rw [hd,Nat.mul_add,Nat.mul_comm T d] at hy'
    change wt x%T+T*i=wt x at hx'
    have := wt_le_add he
    omega
  · have := bin_gap he hT (d := K-1) (show i+(K-1)+1 ≤ wt y/T by omega)
    omega

theorem uniform_bound (t T : ℕ) (hT : 1 ≤ T) :
    ∃ R, ∀ k ≥ 2, redundancy k t T ≤ R := by
  refine ⟨(2*t+1)*(2*t+1)+2+0,fun k hk => ?_⟩
  apply marked_upper hk hT (by omega) _ (fun _ _ => []) (fun _ _ => rfl)
  · intro i h u v hh _ hu _
    have := Nat.mul_le_mul_right T hh
    rw [Nat.one_mul] at this
    omega
  · simpa using Nat.mul_le_mul_left (2*t) hT

theorem stream_near {α : ℝ} {t T H : ℕ} (hT : 1 ≤ T) (hr : α*t ≤ T+1)
    {L : Atoms} {m : Flow H} (hl : Realizes L m) (hm : FeasibleLP α m)
    (i h u v : ℕ) (hh : 1 ≤ h) (hh' : h < H+1) (hu : u < T) (hv : v < T) :
    2*t+1+u ≤ h*T+v+(6*L.length+H+2) +
      walk false (diff (stream t i (u/T:ℝ) L) (stream t (i+h) (v/T:ℝ) L)) := by
  have hTp : (0:ℝ) < T := by exact_mod_cast hT
  have hu' : (u:ℝ)/T ≤ 1 := (div_le_one hTp).mpr (by exact_mod_cast hu.le)
  have hv' : (v:ℝ)/T ≤ 1 := (div_le_one hTp).mpr (by exact_mod_cast hv.le)
  have hu0 : 0 ≤ (u:ℝ)/T := by positivity
  have hv0 : 0 ≤ (v:ℝ)/T := by positivity
  have hs := flow_stream (i := i) (t := t) hl hm hh (show h ≤ H by omega) hu0 hu' hv0 hv'
  have hh0 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hh1 : (h:ℝ) ≤ H := by exact_mod_cast (show h ≤ H by omega)
  have hc := mul_le_mul_of_nonneg_right hr (show 0 ≤ (h:ℝ)+v/T-u/T by linarith)
  have he : (T:ℝ)*((h:ℝ)+v/T-u/T) = h*T+v-u := by field_simp
  have hres : (2:ℝ)*t+1+u ≤ (h:ℝ)*T+v+(6*L.length+H+2)+
      (walk false (diff (stream t i (u/T:ℝ) L) (stream t (i+h) (v/T:ℝ) L)):ℝ) := by
    linarith
  exact_mod_cast hres

theorem achieve {α : ℝ} {H : ℕ} (hα : 0 < α) (hH : 2 / α < H) :
    ∃ (A t₀ : ℕ), ∀ t ≥ t₀, ∀ k ≥ 2,
      (redundancy k t ⌊α*t⌋₊:ℝ) ≤ t * optimum H α + A := by
  obtain ⟨m,hm,hc⟩ := optimum_attained H hα.le
  obtain ⟨L,hl⟩ := decompose m hm.1
  let N := 6*L.length+H+2
  have h' : 0 < H*α-2 := sub_pos.mpr ((div_lt_iff₀ hα).mp hH)
  obtain ⟨n,hn⟩ := exists_nat_gt ((H:ℝ)/(H*α-2))
  obtain ⟨n',hn'⟩ := exists_nat_gt (1/α)
  refine ⟨(H+1)*N+2+2*L.length,max n n',?_⟩
  intro t ht k hk
  let T := ⌊α*t⌋₊
  have h0 : 1 ≤ α*t := by
    have ht' : (n':ℝ) ≤ t := by exact_mod_cast (show n' ≤ t by omega)
    linarith [mul_le_mul_of_nonneg_left ht' hα.le, (div_lt_iff₀ hα).mp hn']
  have hT : 1 ≤ T := Nat.le_floor (by simpa using h0)
  have hr : α*t ≤ T+1 := (Nat.lt_floor_add_one _).le
  have hfar : 2*t ≤ (H+1-1)*T := by
    have ht' : (n:ℝ) ≤ t := by exact_mod_cast (show n ≤ t by omega)
    have hp := mul_le_mul_of_nonneg_right ht' h'.le
    have hh : (2:ℝ)*t ≤ H*(T:ℝ) := by
      linarith [(div_lt_iff₀ h').mp hn, mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg H)]
    simpa using (show 2*t ≤ H*T by exact_mod_cast hh)
  have hcode := marked_upper (N := N) hk hT (by omega) hfar
    (fun i u => stream t i (u/T:ℝ) L) (fun i _ => stream_length t i _ L)
    (stream_near hT hr hl hm)
  have hb := budget_bound t L hl.1
  have hv := hl.2 0 (fun _ => 1)
  rw [hc] at hv
  rw [hv] at hb
  apply le_trans (Nat.cast_le.mpr hcode)
  push_cast
  linarith

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Converse by a return of the entire parity array. For fixed t, its
redundancy is bounded independently of k, so a return eventually exists.
This gives an exact circulation without any limit of empirical measures. -/
open Finset
namespace InfoTheory.PaperProofs.SymbolPairFCC

variable {H T t k r : ℕ} {α : ℝ}

def read (x : Word) (j : ℕ) : Color := (x[j]?.getD false, x[j+1]?.getD false)

theorem walks (a b : Bool) (x y : Word) (h : x.length=y.length) :
    (walk (a != b) (diff x y):ℝ) = ∑ j ∈ range x.length,
      disagreement (read (a::x) j) (read (b::y) j) := by
  induction x generalizing a b y with
  | nil => cases y <;> simp_all [walk,diff]
  | cons c x ih =>
    cases y with
    | nil => simp at h
    | cons d y =>
      have he : (edge (a != b) (c != d):ℝ) = disagreement (a,c) (b,d) := by
        cases a <;> cases b <;> cases c <;> cases d <;> norm_num [edge,bit,disagreement]
      rw [diff,walk,Nat.cast_add,ih c d y (Nat.succ.inj h),he,List.length_cons,
        sum_range_succ',add_comm]
      rfl

theorem path_limit (x y : Word) (h : x.length=y.length) :
    (path false (diff x y) false:ℝ) ≤
      2 + ∑ j ∈ range (x.length-1), disagreement (read x j) (read y j) := by
  have he (a b : Bool) : (edge a b:ℝ) ≤ 1 := by
    cases a <;> cases b <;> norm_num [edge,bit]
  cases x with
  | nil => simp [path_nil,diff,edge,bit]
  | cons a x =>
    cases y with
    | nil => simp at h
    | cons b y =>
      rw [diff,path_cons,path,Nat.cast_add,Nat.cast_add,walks a b x y (Nat.succ.inj h),
        List.length_cons,Nat.add_sub_cancel]
      linarith [he false (a != b),he (lastBit (a != b) (diff x y)) false]

def index (T i : ℕ) (a : Bool) := (i+2)*T + bit a*(T-1) - 2

theorem endpoint_info (hT : 2 ≤ T) (i : ℕ) (a : Bool) :
    index T i a + 2 = (i+2)*T + bit a*(T-1) ∧
    (index T i a + 2)/T = i+2 ∧ index T i a+3 ≤ (i+3)*T := by
  have he : index T i a + 2 = (i+2)*T + bit a*(T-1) := by
    unfold index
    rw [Nat.add_mul]
    omega
  rw [he]
  refine ⟨rfl, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.mul_comm (i+2), Nat.add_mul_div_left _ _ (by omega)]
    have ht : bit a*(T-1) < T := by cases a <;> simp [bit] <;> omega
    rw [Nat.div_eq_of_lt ht,Nat.zero_add]
  · have ht : bit a*(T-1) < T := by cases a <;> simp [bit] <;> omega
    rw [Nat.add_mul i 3]
    rw [Nat.add_mul] at he
    omega

theorem endpoint_difference (hT : 2 ≤ T) (i h : ℕ) (hh : 1 ≤ h) (a b : Bool) :
    index T i a < index T (i+h) b ∧
    (index T (i+h) b:ℝ) ≤ index T i a + T*lag h a b + 1 := by
  have ha := (endpoint_info hT i a).1
  have hb := (endpoint_info hT (i+h) b).1
  constructor
  · have h1 := Nat.mul_le_mul_right T hh
    rw [Nat.one_mul] at h1
    simp only [Nat.add_mul] at ha hb
    cases a <;> cases b <;> simp [bit] at ha hb <;> omega
  · have hr (i : ℕ) (a : Bool) :
        (index T i a:ℝ)+2 = (i+2)*T + bit a*((T:ℝ)-1) := by
      have h := (endpoint_info hT i a).1
      exact_mod_cast (show (index T i a:ℝ)+2 = (i+2)*T + bit a*((T:ℝ)-1) by
        have h' := congrArg (Nat.cast (R := ℝ)) h
        push_cast [Nat.cast_sub (by omega : 1 ≤ T)] at h'
        exact h')
    have h1 := hr i a
    have h2 := hr (i+h) b
    rw [Nat.cast_add] at h2
    unfold lag
    cases a <;> cases b <;> simp only [bit,Nat.cast_zero,Nat.cast_one] at * <;> linarith

def observe (T k : ℕ) (p : Word → Word) (j : ℕ) : Phase :=
  fun i a => read (p (nested k (index T i a))) j

theorem observed_gap {p : Word → Word} (hp : GoodOn (fun x => x.length=k) t T r p)
    (hT : 2 ≤ T) (i h : ℕ) (hh : 1 ≤ h) (hk : (i+h+3)*T ≤ k) (a b : Bool) :
    2*(t:ℝ)-T*lag h a b-3 ≤
      ∑ j ∈ range (r-1), mismatch (observe T k p j) i (i+h) a b := by
  let x := nested k (index T i a)
  let y := nested k (index T (i+h) b)
  obtain ⟨hij,hd⟩ := endpoint_difference hT i h hh a b
  have hy : index T (i+h) b+3 ≤ k := le_trans (endpoint_info hT _ _).2.2 hk
  have hx : index T i a+3 ≤ k := by omega
  have hl : x.length = k := nested_length hx
  have hr : y.length = k := nested_length hy
  have hb : wt x / T ≠ wt y / T := by
    unfold x y
    rw [nested_weight hx,nested_weight hy,(endpoint_info hT _ _).2.1,
      (endpoint_info hT _ _).2.1]
    omega
  have hs := hp.2 _ _ hl hr hb
  have he := joins (x := x) (y := y) (by rw [hl]; omega)
    (hl.trans hr.symm) (p x) (p y)
  rw [show finalBit x = false from nested_final hx, show finalBit y = false from nested_final hy,
    show first x = false by rfl, show first y = false by rfl,
    show dpair x y = index T (i+h) b - index T i a + 1 from nested_dist hij hy] at he
  have hc := path_limit (p x) (p y) ((hp.1 _ hl).trans (hp.1 _ hr).symm)
  rw [hp.1 _ hl] at hc
  have hn : 2*t + index T i a ≤ index T (i+h) b + path false (diff (p x) (p y)) false := by
    simp [edge,bit] at he
    omega
  have hn' : (2*t:ℝ) + index T i a ≤ index T (i+h) b + (path false (diff (p x) (p y)) false:ℝ) := by
    exact_mod_cast hn
  apply le_trans _ (show (path false (diff (p x) (p y)) false:ℝ)-2 ≤ _ by
    exact sub_le_iff_le_add'.mpr hc)
  linarith

theorem orbit_closed (s : Phase) (N H : ℕ) (h : ∀ i < H, s (N+i)=s i) :
    Circulation (orbit s N H) := by
  constructor
  · intro w
    unfold orbit
    exact sum_nonneg fun _ _ => by split <;> norm_num
  intro g
  rw [eval_orbit,eval_orbit]
  have he : src (window s N H) = src (window s 0 H) := by
    funext a
    simp only [src,window,Fin.val_castSucc,Nat.zero_add,h _ a.isLt]
  have hs := sum_range_succ' (fun i => g (src (window s i H))) N
  rw [sum_range_succ,he] at hs
  simp only [window_succ] at hs
  exact add_right_cancel hs

def measure (H r u N : ℕ) (S : ℕ → Phase) : Flow H :=
  fun w => ∑ j ∈ range (r-1), orbit (fun i => S j (u+i)) N H w

theorem eval_measure (r u N : ℕ) (S : ℕ → Phase) (g : Windows H → ℝ) :
    value (measure H r u N S) g =
      ∑ i ∈ range N, ∑ j ∈ range (r-1), g (window (S j) (u+i) H) := by
  have he (j : ℕ) :
      value (orbit (fun i => S j (u+i)) N H) g =
        ∑ i ∈ range N, g (window (S j) (u+i) H) := by
    rw [eval_orbit]
    apply sum_congr rfl
    intro i _
    congr 1
    funext a
    simp [window,Nat.add_assoc]
  rw [sum_comm (s := range N)]
  simp only [value, measure, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => he j

def states (H R : ℕ) := Fintype.card (Fin H → Fin R → Letter)

theorem return_time (H R : ℕ) (S : ℕ → Phase) :
    ∃ u N, 0 < N ∧ u+N ≤ states H R ∧
      ∀ j < R, ∀ i < H, S j (u+(N+i)) = S j (u+i) := by
  let f (x : Fin (states H R + 1)) : Fin H → Fin R → Letter :=
    fun i j => S j.val (x.val+i.val)
  have h : ∃ a b, a < b ∧ f a = f b := by
    obtain ⟨a,b,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [states])
    rcases lt_or_gt_of_ne hn with hab|hab
    · exact ⟨a,b,hab,he⟩
    · exact ⟨b,a,hab,he.symm⟩
  obtain ⟨a,b,hab,he⟩ := h
  refine ⟨a.val,b.val-a.val,by omega,by omega,?_⟩
  intro j hj i hi
  rw [show a.val+(b.val-a.val+i)=b.val+i by omega]
  exact congrFun (congrFun he.symm ⟨i,hi⟩) ⟨j,hj⟩

theorem measured (H R : ℕ) (S : ℕ → Phase) (hr : r ≤ R) :
    ∃ u N, 0 < N ∧ u+N ≤ states H R ∧ Circulation (measure H r u N S) := by
  obtain ⟨u,N,hN,hl,hs⟩ := return_time H R S
  have hc (j : ℕ) (hj : j ∈ range (r-1)) :
      Circulation (orbit (fun i => S j (u+i)) N H) :=
    orbit_closed _ N H (hs j (by have := mem_range.mp hj; omega))
  refine ⟨u,N,hN,hl,?_,?_⟩
  · exact fun w => sum_nonneg fun j hj => (hc j hj).1 w
  intro g
  unfold value measure
  simp only [Finset.sum_mul]
  rw [sum_comm,sum_comm (s := univ)]
  exact sum_congr rfl fun j hj => (hc j hj).2 g

theorem lp_lower_aux (ht : 1 ≤ t) (hT : 2 ≤ T) (hα : (T:ℝ) ≤ α*t)
    {R : ℕ} (hk : (states H R + H + 3)*T ≤ k)
    (hr : redundancy k t T ≤ R) :
    t * optimum H α ≤ (redundancy k t T:ℝ) + 3*(H+1) := by
  let r := redundancy k t T
  obtain ⟨p,hp⟩ := feasible_min k t T
  let S := observe T k p
  obtain ⟨u,N,hN,hu,hc⟩ := measured H R S hr
  let M := measure H r u N S
  obtain ⟨E,hE,hEv,hEp⟩ := emergency H
  let m : Flow H := fun w => (M w/N+3*E w)/t
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have he (g : Windows H → ℝ) :
      value m g = (value M g/N+3*value E g)/t := by
    simp only [value, m, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun w _ => by ring
  have hb : Circulation m := by
    constructor
    · intro w
      exact div_nonneg (add_nonneg (div_nonneg (hc.1 w) hn.le)
        (mul_nonneg (by norm_num) (hE.1 w))) ht'.le
    intro g
    have hh : Balanced M := hc.2
    rw [he,he,hh g,hE.2 g]
  have hf : FeasibleLP α m := by
    refine ⟨hb,?_⟩
    intro h hh hh' a b
    let g : Windows H → ℝ := fun w => point w h a b
    have hl : (N:ℝ)*(2*t-T*lag h a b-3) ≤ value M g := by
      unfold M
      rw [eval_measure]
      have hv : (N:ℝ)*(2*t-T*lag h a b-3) =
          ∑ _i ∈ range N, (2*(t:ℝ)-T*lag h a b-3) := by simp; ring
      rw [hv]
      apply sum_le_sum
      intro i hi
      have hik : (u+i+h+3)*T ≤ k := by
        have := mem_range.mp hi
        exact (Nat.mul_le_mul_right T (show u+i+h+3 ≤ states H R+H+3 by omega)).trans hk
      simpa only [g,point,window,Fin.val_zero,Nat.add_zero,Nat.min_eq_left hh',S,mismatch]
        using observed_gap hp hT (u+i) h hh hik a b
    change 2 - α*lag h a b ≤ value m g
    rw [he,le_div_iff₀ ht']
    have h0 : 2*(t:ℝ)-T*lag h a b-3 ≤ value M g/N :=
      (le_div_iff₀ hn).mpr (by rw [mul_comm]; exact hl)
    have h1 : 1 ≤ value E g := hEp h hh hh' a b
    linarith only [h0,h1,mul_le_mul_of_nonneg_right hα (lag_nonneg hh a b)]
  have hv : value M (fun _ => 1) = N*((r-1:ℕ):ℝ) := by
    unfold M
    rw [eval_measure]
    simp
  have hd := optimal (show feasibleMass H α (value m (fun _ => 1)) from ⟨m,hf,le_rfl⟩)
  rw [he,hv,hEv,mul_div_cancel_left₀ _ hn.ne'] at hd
  have hle : ((r-1:ℕ):ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
  rw [mul_comm]
  exact ((le_div_iff₀ ht').mp hd).trans (add_le_add_left hle _)

theorem lp_lower (H : ℕ) (hα : 0 < α) :
    ∃ t₀, ∀ t : ℕ, t₀ ≤ t → ∃ K, ∀ k ≥ K,
      t * optimum H α ≤ (redundancy k t ⌊α*t⌋₊:ℝ) + 3*(H+1) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/α)
  refine ⟨n+1,?_⟩
  intro t ht
  have h0 : 2 ≤ α*t := by
    have he : (n:ℝ) ≤ t := by exact_mod_cast (show n ≤ t by omega)
    linarith [mul_le_mul_of_nonneg_left he hα.le,(div_lt_iff₀ hα).mp hn]
  have hT : 2 ≤ ⌊α*t⌋₊ := Nat.le_floor (by simpa using h0)
  obtain ⟨R,hR⟩ := uniform_bound t ⌊α*t⌋₊ (by omega)
  refine ⟨max 2 ((states H R+H+3)*⌊α*t⌋₊),?_⟩
  intro k hk
  exact lp_lower_aux (R := R) (by omega) hT (Nat.floor_le (by positivity)) (by omega)
    (hR k (by omega))

end InfoTheory.PaperProofs.SymbolPairFCC
end
