module
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Flow
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.SpecificLimits.Basic
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Transforms

/-! Interpolation of rational circulations, limiting rates and scaling. -/
@[expose] public section
noncomputable section

/-! ## Mix -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

/- Threshold interpolation, following SymbolPairFCCSupport.Limit.
Each of the three interior counts can cost up to h in Lee distance. -/
def hits (s : Phase q) (i j : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, y, z => lee (s i (decide (0<y)) - s j (decide (0<z))) +
    hits s i j n (y-1) (z-1)

def mix (y z : ℝ) (d : Bool → Bool → ℝ) :=
  min y z*d true true + (y-min y z)*d true false +
    (z-min y z)*d false true + (1-max y z)*d false false

omit [NeZero q] in
theorem exact_hits (s : (Phase q)) (i j n y z : ℕ) (hy : y ≤ n) (hz : z ≤ n) :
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
    rw [hits, Nat.cast_add, ih (y-1) (z-1) (by omega) (by omega)]
    have hp (k : ℕ) : (0:ℝ) ≤ k+1 := by positivity
    unfold mismatch disagreement
    cases y <;> cases z <;>
      simp [Nat.cast_min, min_add_add_right, max_add_add_right, Nat.cast_nonneg, hp] <;> ring

def countBits (v : ℝ) := ⌊v⌋₊+1
def cutoff (v y : ℝ) := ⌊v*y⌋₊

omit [NeZero q] in
theorem rounded_hits (s : (Phase q)) (i j : ℕ) {v y z : ℝ} (hv : 0 ≤ v)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    v*mix y z (mismatch s i j) ≤
      hits s i j (countBits v) (cutoff v y) (cutoff v z) + (3:ℝ)*half q := by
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
  have hb (a b : Bool) : 0 ≤ mismatch s i j a b ∧ mismatch s i j a b ≤ half q := by
    unfold mismatch disagreement
    exact ⟨by positivity,by exact_mod_cast lee_bound _⟩
  have aux (x y : ℝ) (d : ℝ) (hd : 0 ≤ d ∧ d ≤ half q) (h : x ≤ y+1) :
      x*d ≤ y*d + half q := by nlinarith [mul_le_mul_of_nonneg_right h hd.1]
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

omit [NeZero q] in
theorem payout_mix (L : (Atoms q)) (i j : ℕ) (y z : ℝ) :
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


end InfoTheory.PaperProofs.LeeWeightFCLC.LP

/-! ## Interpolation -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]
variable {d : Mode} {H r u T t : ℕ} {α : ℝ} {m : Flow q H}

/-- For the separable class it is enough to reproduce every distance by a
literal concatenation. This allows us to group the position columns at the end. -/
def Layout (d : Mode) (T : ℕ) (p : ℕ → Word q r) : Prop :=
  (d = .bin → ∀ x y, x/T = y/T → p x = p y) ∧
  (d = .sep → ∃ u v, r = u+v ∧ ∃ a : ℕ → Word q u, ∃ b : ℕ → Word q v,
    ∀ x y, leeDist (p x) (p y) = leeDist (a (x%T)) (a (y%T)) +
      leeDist (b (x/T)) (b (y/T)))

omit [NeZero q] in
theorem Layout.binOnly (d : Mode) (enc : ℕ → Word q r) :
    Layout d T (fun x => enc (x/T)) := by
  refine ⟨fun _ _ _ h => congrArg enc h,fun _ =>
    ⟨0,r,by omega,fun _ => Fin.elim0,enc,?_⟩⟩
  intro x y
  rw [self_dist, zero_add]

omit [NeZero q] in
theorem Layout.residue (enc : ℕ → Word q r) :
    Layout .sep T (fun x => enc (x%T)) := by
  refine ⟨by simp,fun _ => ⟨r,0,rfl,enc,fun _ => Fin.elim0,?_⟩⟩
  intro x y
  rw [self_dist,add_zero]

omit [NeZero q] in
theorem Layout.append {p : ℕ → Word q r} {enc : ℕ → Word q u} (hp : Layout d T p) (hq : Layout d T enc) :
    Layout d T (fun x => Fin.append (p x) (enc x)) := by
  constructor
  · intro hd x y he
    dsimp
    rw [hp.1 hd x y he,hq.1 hd x y he]
  intro hd
  obtain ⟨a,b,hr,p₁,p₂,hp⟩ := hp.2 hd
  obtain ⟨c,e,hu,q₁,q₂,hq⟩ := hq.2 hd
  refine ⟨a+c,b+e,by omega,fun i => Fin.append (p₁ i) (q₁ i),
    fun i => Fin.append (p₂ i) (q₂ i),?_⟩
  intro x y
  simp only [append_dist,hp,hq]
  omega


theorem Layout.rate_bound (hT : 0 < T) {p : ℕ → Word q r} (hp : Layout d T p) (hc : Chain T t p) :
    red d q T t ≤ r := by
  cases d with
  | wt => exact red_le ⟨p,trivial,hc⟩
  | bin =>
    refine red_le ⟨p,⟨fun i => p (T*i),?_⟩,hc⟩
    exact funext fun x => (hp.1 rfl _ x (Nat.mul_div_cancel_left _ hT)).symm
  | sep =>
    obtain ⟨u,v,rfl,a,b,hd⟩ := hp.2 rfl
    refine red_le ⟨fun x => Fin.append (a (x%T)) (b (x/T)),⟨u,v,rfl,a,b,rfl⟩,?_⟩
    intro x y hxy
    rw [append_dist,← hd]
    exact hc x y hxy

def block (s : Phase q) (i n y : ℕ) : Word q n :=
  fun j => s i (decide (j.val < y))

omit [NeZero q] in
theorem block_dist {s : Phase q} (i j n y z : ℕ) :
    leeDist (block s i n y) (block s j n z) = hits s i j n y z := by
  unfold leeDist block
  induction n generalizing y z with
  | zero => simp [hits]
  | succ n ih =>
    rw [Fin.sum_univ_succ,hits]
    congr 1
    rw [← ih]
    refine sum_congr rfl fun k _ => ?_
    simp only [Fin.val_succ,show k.val+1 < y ↔ k.val < y-1 by omega,
      show k.val+1 < z ↔ k.val < z-1 by omega]

variable (hq : 2 ≤ q)
include hq in
omit [NeZero q] in
theorem allowed_stream (hH : 0 < H) {s : (Phase q)} (hw : ∀ i, Allowed d (window s i H)) :
    (d = .wt ∨ (∀ i, s i true = s i false) ∨ d = .sep ∧ s = (fun _ => tap q)) := by
  by_cases h : d = .wt
  · exact Or.inl h
  right
  have hu (i : ℕ) : BinEdge (window s i H) ∨ d = .sep ∧ Therm (window s i H) :=
    (hw i).resolve_left h
  have same (i : ℕ) : s i true = s i false ↔ s (i+1) true = s (i+1) false := by
    rcases hu i with hb|⟨_,ht⟩
    · exact ⟨fun _ => hb ⟨1,by omega⟩,fun _ => hb 0⟩
    · have hx (k : Fin (H+1)) : window s i H k true ≠ window s i H k false := by
        rw [ht,ht]; exact (tap_ne hq).symm
      exact ⟨fun he => False.elim (hx 0 he),fun he => False.elim (hx ⟨1,by omega⟩ he)⟩
  have all (i : ℕ) : s i true = s i false ↔ s 0 true = s 0 false := by
    induction i with
    | zero => rfl
    | succ i ih => exact (same i).symm.trans ih
  by_cases he : s 0 true = s 0 false
  · exact Or.inl fun i => (all i).mpr he
  have ht (i : ℕ) := (hu i).resolve_left (fun hb => he ((all i).mp (hb 0)))
  exact Or.inr ⟨(ht 0).1,funext fun i => funext fun a => (ht i).2 0 a⟩

def relative (T x : ℕ) := ((x%T:ℕ) : ℝ) / ((T:ℝ)-1)

def streamBlock (t T : ℕ) (s : (Phase q)) (w : ℝ) (x : ℕ) : Word q (countBits (t*w)) :=
  block s (x/T) (countBits (t*w)) (cutoff (t*w) (relative T x))

include hq in
omit [NeZero q] in
theorem block_shape (hH : 0 < H) {s : (Phase q)} (hw : ∀ i, Allowed d (window s i H)) (w : ℝ) :
    Layout d T (streamBlock t T s w) := by
  rcases allowed_stream hq hH hw with rfl | hb | ⟨rfl,rfl⟩
  · exact ⟨by simp,by simp⟩
  · let enc (i : ℕ) : Word q (countBits (t*w)) := fun _ => s i false
    have he : streamBlock t T s w = fun x => enc (x/T) := by
      funext x j
      unfold streamBlock block enc
      cases decide (j.val < cutoff (t*w) (relative T x)) <;> simp [hb]
    rw [he]
    exact Layout.binOnly d enc
  · exact Layout.residue (T := T) (fun a =>
      block (fun _ => tap q) 0 (countBits (t*w)) (cutoff (t*w) ((a:ℝ)/((T:ℝ)-1))))

theorem relative_bounds (hT : 2 ≤ T) (x : ℕ) :
    0 ≤ relative T x ∧ relative T x ≤ 1 ∧ relative T x * ((T:ℝ)-1) = (x%T:ℕ) := by
  have hp : 0 < (T:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast hT)
  have hm : ((x%T:ℕ):ℝ)+1 ≤ T := by exact_mod_cast Nat.mod_lt x (by omega : 0 < T)
  exact ⟨div_nonneg (by positivity) hp.le,(div_le_one hp).mpr (by linarith),
    div_mul_cancel₀ _ hp.ne'⟩

include hq in
omit [NeZero q] in
theorem grid {L : (Atoms q)} (hH : 0 < H) (hT : 2 ≤ T) (t : ℕ)
    (hn : ∀ l ∈ L, 0 ≤ l.2) (hs : ∀ l ∈ L, ∀ i, Allowed d (window l.1 i H)) :
    ∃ n : ℕ, ∃ p : ℕ → Word q n, Layout d T p ∧
    (n:ℝ) ≤ t*payout L (fun _ => 1) + L.length ∧
    ∀ x y, (t:ℝ)*payout L (fun s => mix (relative T x) (relative T y)
        (mismatch s (x/T) (y/T))) ≤
      (leeDist (p x) (p y) : ℝ) + 3*(half q*L.length) := by
  induction L with
  | nil =>
    refine ⟨0,fun _ => Fin.elim0,Layout.binOnly d (fun _ => Fin.elim0),?_ ,?_⟩ <;>
      simp [payout]
  | cons l L ih =>
    obtain ⟨s,w⟩ := l
    have hw : 0 ≤ w := hn (s,w) (by simp)
    have hv : 0 ≤ (t:ℝ)*w := by positivity
    have hsw : ∀ i, Allowed d (window s i H) := hs (s,w) (by simp)
    obtain ⟨n,p,hp,hn',hd⟩ := ih (fun l hl => hn l (List.mem_cons_of_mem _ hl))
      (fun l hl => hs l (List.mem_cons_of_mem _ hl))
    refine ⟨countBits (t*w)+n, fun x => Fin.append (streamBlock t T s w x) (p x),
      (block_shape hq hH hsw w).append hp, ?_, ?_⟩
    · have hf := Nat.floor_le hv
      simp only [countBits,payout,List.map_cons,List.sum_cons,List.length_cons,
        Nat.cast_add,Nat.cast_one,mul_one] at hn' ⊢
      linarith
    intro x y
    obtain ⟨hx,hx',_⟩ := relative_bounds hT x
    obtain ⟨hy,hy',_⟩ := relative_bounds hT y
    have hh := rounded_hits s (x/T) (y/T) hv hx hx' hy hy'
    specialize hd x y
    rw [append_dist]
    simp only [payout,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      streamBlock,block_dist] at hd ⊢
    linarith only [hh,hd]

include hq in
theorem interpolated (hH : 0 < H) (hT : 2 ≤ T) (t : ℕ)
    (hm : Restricted d α m) {L : (Atoms q)} (hl : Realizes L m) (hs : Supported m L) :
    ∃ n : ℕ, ∃ p : ℕ → Word q n, Layout d T p ∧
    (n:ℝ) ≤ t*value m (fun _ => 1) + L.length ∧
    ∀ x y h, x/T+h = y/T → 1 ≤ h → h ≤ H →
      (t:ℝ)*(2-α*(h+relative T y-relative T x)) ≤
      (leeDist (p x) (p y) : ℝ) + 3*(half q*L.length) := by
  have ho (l : (Phase q) × ℝ) (he : l ∈ L) (i : ℕ) : Allowed d (window l.1 i H) := by
    by_contra h
    exact ((hs l he).1 i).ne' (hm.2.1 _ h)
  obtain ⟨n,p,hp,hn,hd⟩ := grid hq hH hT t hl.1 ho
  have hv := hl.2 0 (fun _ => 1)
  exact ⟨n,p,hp,by rw [← hv]; exact hn, fun x y h he hh hh' => by
    apply le_trans _ (hd x y)
    rw [payout_mix,← mix_linear]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    obtain ⟨hx,hx',_⟩ := relative_bounds hT x
    obtain ⟨hy,hy',_⟩ := relative_bounds hT y
    apply mix_mono hx hx' hy hy'
    intro a b
    have heq := hl.2 (x/T) (fun w => point w h a b)
    simp only [point,window,Fin.val_zero,Nat.add_zero,Nat.min_eq_left hh',he] at heq
    apply (hm.1.2 h hh hh' a b).trans
    simpa only [point, mismatch, Nat.min_eq_left hh'] using heq.ge⟩



def suffix (q H B i : ℕ) := path q (B*(H+1)) (B*(i%(H+1)))

include hq in
theorem suffix_dist (B : ℕ) {i j : ℕ} (hij : i < j) (hh : j-i ≤ H) :
    B ≤ leeDist (suffix q H B i) (suffix q H B j) := by
  have hw (i : ℕ) : B*(i%(H+1)) ≤ B*(H+1)*half q :=
    (Nat.mul_le_mul_left B (Nat.mod_lt i (Nat.succ_pos H)).le).trans
      (by simpa using Nat.mul_le_mul_left (B*(H+1)) (show 1 ≤ half q by unfold half; omega))
  unfold suffix
  rw [path_dist (hw i) (hw j)]
  have hne : i%(H+1) ≠ j%(H+1) := by
    intro he
    have hm : Nat.ModEq (H+1) i j := he
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hm.dvd'
    omega
  unfold gap
  rcases lt_or_gt_of_ne hne with h|h
  · have := Nat.mul_le_mul_left B (show i%(H+1)+1 ≤ j%(H+1) from h)
    rw [Nat.mul_succ] at this
    omega
  · have := Nat.mul_le_mul_left B (show j%(H+1)+1 ≤ i%(H+1) from h)
    rw [Nat.mul_succ] at this
    omega

theorem interpolation_loss (hT : 2 ≤ T) (ha : α*t ≤ (T:ℝ)+1)
    {x y h D L : ℕ} (he : x/T+h = y/T) (hh : 1 ≤ h) (hh' : h ≤ H)
    (hc : (t:ℝ)*(2-α*(h+relative T y-relative T x)) ≤ (D:ℝ)+3*L) :
    2*t+1 ≤ gap x y + (D+(3*L+H+3)) := by
  obtain ⟨hx,hx',ex⟩ := relative_bounds hT x
  obtain ⟨hy,hy',ey⟩ := relative_bounds hT y
  have hl : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hu : (h:ℝ) ≤ H := by exact_mod_cast hh'
  have hh0 : 0 ≤ (h:ℝ)+relative T y-relative T x := by linarith
  have hc' := mul_le_mul_of_nonneg_right ha hh0
  have hgap : T*h+y%T ≤ gap x y+x%T := by
    have h1 := Nat.mod_add_div x T
    have h2 := Nat.mod_add_div y T
    rw [← he,Nat.mul_add] at h2
    unfold gap
    omega
  have hd : (T:ℝ)*h+(y%T:ℕ) ≤ (gap x y:ℝ)+(x%T:ℕ) := by exact_mod_cast hgap
  have hb : 2*(t:ℝ)+1 ≤ (gap x y:ℝ)+(D+(3*L+(H:ℝ)+3)) := by
    linarith only [hx,hy',ex,ey,hu,hc',hd,hc]
  exact_mod_cast hb

include hq in
theorem finish_code (hT : 2 ≤ T) (hh : 2*t ≤ H*T) (ha : α*t ≤ (T:ℝ)+1)
    {L : ℕ} {p : ℕ → Word q r} (hp : Layout d T p)
    (hd : ∀ x y h, x/T+h = y/T → 1 ≤ h → h ≤ H →
      (t:ℝ)*(2-α*(h+relative T y-relative T x)) ≤
      (leeDist (p x) (p y) : ℝ) + 3*(half q*L)) :
    red d q T t ≤ r+(3*(half q*L)+H+3)*(H+1) := by
  let B := 3*(half q*L)+H+3
  let enc := fun x => Fin.append (p x) (suffix q H B (x/T))
  have hen : Layout d T enc := hp.append (Layout.binOnly d (suffix q H B))
  have hpos : 0 < T := by omega
  apply hen.rate_bound hpos
  have aux (x y : ℕ) (hlt : x/T < y/T) : 2*t+1 ≤ gap x y + leeDist (enc x) (enc y) := by
    by_cases hk : y/T-x/T ≤ H
    · have he : x/T+(y/T-x/T) = y/T := by omega
      have hy := interpolation_loss (L := half q*L) hT ha he (by omega) hk (by simpa using hd _ _ _ he (by omega) hk)
      unfold enc
      rw [append_dist]
      exact hy.trans (Nat.add_le_add_left (Nat.add_le_add_left (suffix_dist hq B hlt hk) _) _)

    · have hm := Nat.mul_le_mul_left T (show x/T+1+H ≤ y/T by omega)
      rw [Nat.mul_add,Nat.mul_succ,mul_comm T H] at hm
      have := Nat.mod_lt x hpos
      have := Nat.mod_add_div x T
      have := Nat.mod_add_div y T
      unfold gap; omega
  intro x y hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux x y h
  · rw [dist_symm,show gap x y = gap y x from Nat.add_comm _ _]
    exact aux y x h

include hq in
theorem code_upper {H : ℕ} (hH : 0 < H) :
    ∃ K : ℝ, ∀ d : Mode, ∀ t T : ℕ, 2 ≤ T → 2*t ≤ H*T → ∀ α : ℝ,
      0 < α → T = ⌊α*t⌋₊ → red d q T t ≤ t*Cost q d H α + K := by
  obtain ⟨B,hB⟩ := uniformly_realized (q := q) H
  refine ⟨((B+(3*(half q*B)+H+3)*(H+1):ℕ):ℝ), fun d t T hT ht α hα he => ?_⟩
  obtain ⟨m,hm,heq⟩ := cost_attained hq d H hα.le
  obtain ⟨L,hL,hl,hs⟩ := hB m hm.1.1
  obtain ⟨n,p,hp,hn,hd⟩ := interpolated hq hH hT t hm hL hs
  have ha : α*t ≤ (T:ℝ)+1 := by rw [he]; exact (Nat.lt_floor_add_one _).le
  have hx := finish_code hq hT ht ha hp hd
  have hle : red d q T t ≤ n+(3*(half q*B)+H+3)*(H+1) :=
    hx.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_left (half q) hl; omega)) _)
  have hle' : (red d q T t:ℝ) ≤ n+((3*(half q*B)+H+3)*(H+1):ℕ) := by exact_mod_cast hle
  rw [heq] at hn
  have hl' : (L.length:ℝ) ≤ B := by exact_mod_cast hl
  rw [Nat.cast_add]
  linarith

end InfoTheory.PaperProofs.LeeWeightFCLC.LP

/-! ## Limits -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]
open Filter Finset
open scoped Topology

variable {a α β : ℝ} {H t k : ℕ}

def scaledRate (q : ℕ) [NeZero q] (d : Mode) (α : ℝ) (t : ℕ) := (red d q ⌊α*t⌋₊ t : ℝ)/t
def curve (q : ℕ) [NeZero q] (d : Mode) (α : ℝ) := Cost q d (⌈2/α⌉₊+1) α

theorem horizon_eventually (ha : 0 < a) (hH : 2/a < H) :
    ∀ᶠ t : ℕ in atTop, 2 ≤ ⌊a*t⌋₊ ∧ 2*t ≤ H*⌊a*t⌋₊ := by
  have hx := (div_lt_iff₀ ha).mp hH
  have hp : 0 < (H:ℝ)*a-2 := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((H:ℝ)/((H:ℝ)*a-2))
  obtain ⟨m,hm⟩ := exists_nat_gt (2/a)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop m] with t ht ht'
  have hz := (div_lt_iff₀ hp).mp (hn.trans_le (Nat.cast_le.mpr ht))
  have hy := (div_lt_iff₀ ha).mp (hm.trans_le (Nat.cast_le.mpr ht'))
  constructor
  · apply Nat.le_floor
    push_cast
    linarith
  have hh := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (a*t)).le (Nat.cast_nonneg H)
  have he : 2*(t:ℝ) ≤ H*(⌊a*t⌋₊:ℝ) := by linarith
  exact_mod_cast he

variable (hq : 2 ≤ q)
include hq

theorem uniform_sandwich (ha : 0 < a) (hH : 2/a < H) :
    ∃ K : ℝ, ∀ᶠ t : ℕ in atTop, ∀ α : ℝ, a ≤ α → ∀ d : Mode,
      0 ≤ (red d q ⌊α*t⌋₊ t:ℝ)-t*Cost q d H α ∧
      (red d q ⌊α*t⌋₊ t:ℝ)-t*Cost q d H α ≤ K := by
  have hp : 0 < H := Nat.cast_pos.mp ((show 0 < 2/a by positivity).trans hH)
  obtain ⟨K,hK⟩ := code_upper hq hp
  refine ⟨K,?_⟩
  filter_upwards [horizon_eventually ha hH,eventually_ge_atTop 1] with t ht hp'
  intro α hα d
  have hx := Nat.floor_mono (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg t))
  have hT := ht.1.trans hx
  have hα' := ha.trans_le hα
  exact ⟨sub_nonneg.mpr (code_lower hq d H hp' (by omega) (Nat.floor_le (by positivity))),
    sub_le_iff_le_add'.mpr (hK d t _ hT (ht.2.trans (Nat.mul_le_mul_left H hx)) α hα' rfl)⟩

theorem fixed_limit (d : Mode) (ha : 0 < α) (hH : 2/α < H) :
    Tendsto (scaledRate q d α) atTop (𝓝 (Cost q d H α)) := by
  obtain ⟨K,hK⟩ := uniform_sandwich hq ha hH
  have hu : Tendsto (fun t : ℕ => Cost q d H α + K/t) atTop (𝓝 (Cost q d H α)) := by
    simpa using (tendsto_const_nhds (x := Cost q d H α)).add (tendsto_const_div_atTop_nhds_zero_nat K)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := Cost q d H α)) hu
  · filter_upwards [hK,eventually_ge_atTop 1] with t ht hp
    have ht' : (0:ℝ) < t := by exact_mod_cast hp
    exact (le_div_iff₀ ht').mpr (by rw [mul_comm]; exact sub_nonneg.mp (ht α le_rfl d).1)
  · filter_upwards [hK,eventually_ge_atTop 1] with t ht hp
    have ht' : (0:ℝ) < t := by exact_mod_cast hp
    have := (ht α le_rfl d).2
    unfold scaledRate
    field_simp
    linarith

theorem curve_limit (d : Mode) (ha : 0 < α) :
    Tendsto (scaledRate q d α) atTop (𝓝 (curve q d α)) := by
  exact fixed_limit hq d ha (by push_cast; linarith [Nat.le_ceil (2/α)])

theorem curve_eq (d : Mode) (ha : 0 < α) (hH : 2/α < H) :
    curve q d α = Cost q d H α :=
  tendsto_nhds_unique (curve_limit hq d ha) (fixed_limit hq d ha hH)

omit hq [NeZero q] in
theorem horizon_mono (ha : 0 < α) (h : α ≤ β) (hH : 2/α < H) :
    2/β < H := lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) ha h) hH

theorem curve_convex (d : Mode) : ConvexOn ℝ (Set.Ioi 0) (curve q d) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy u v hu hv huv
  change 0 < x at hx
  change 0 < y at hy
  simp only [smul_eq_mul]
  have h0 := lt_min hx hy
  have hz : min x y ≤ u*x+v*y := by
    linarith [mul_le_mul_of_nonneg_left (min_le_left x y) hu,
      mul_le_mul_of_nonneg_left (min_le_right x y) hv,
      congrArg (fun z => z * min x y) huv]
  obtain ⟨H,hH⟩ := exists_nat_gt (2/min x y)
  rw [curve_eq hq d hx (horizon_mono h0 (min_le_left _ _) hH),
      curve_eq hq d hy (horizon_mono h0 (min_le_right _ _) hH),
      curve_eq hq d (h0.trans_le hz) (horizon_mono h0 hz hH),show v=1-u by linarith]
  exact cost_convex hq d H hx.le hy.le hu (by linarith)

theorem curve_continuous (d : Mode) : ContinuousOn (curve q d) (Set.Ioi 0) :=
  (curve_convex hq d).continuousOn isOpen_Ioi

theorem curve_piecewise (d : Mode) (ha : 0 < α) :
    ∃ L : Finset (ℚ × ℚ), L.Nonempty ∧ ∀ x ≥ α, ∀ C,
      curve q d x ≤ C ↔ ∀ l ∈ L, (l.1:ℝ)+l.2*x ≤ C := by
  obtain ⟨H,hH⟩ := exists_nat_gt (2/α)
  obtain ⟨L,hl,h⟩ := envelope hq d H
  refine ⟨L,hl,?_⟩
  intro x hx C
  have hp := ha.trans_le hx
  rw [curve_eq hq d hp (horizon_mono ha hx hH),← h x hp.le]
  refine ⟨?_,cost_le⟩
  intro h0
  obtain ⟨m,hm,he⟩ := cost_attained hq d H hp.le
  exact ⟨m,hm,he.le.trans h0⟩

omit hq [NeZero q] in
theorem width_pos (ha : 0 < α) : ∀ᶠ t : ℕ in atTop, 0 < ⌊α*t⌋₊ := by
  obtain ⟨H,hH⟩ := exists_nat_gt (2/α)
  filter_upwards [horizon_eventually ha hH] with t ht
  omega


theorem curve_anti (d : Mode) (ha : 0 < α) (hab : α ≤ β) :
    curve q d β ≤ curve q d α := by
  obtain ⟨H,hH⟩ := exists_nat_gt (2/α)
  rw [curve_eq hq d ha hH,curve_eq hq d (ha.trans_le hab) (horizon_mono ha hab hH)]
  obtain ⟨m,⟨⟨hc,hd⟩,hs,ht⟩,he⟩ := cost_attained hq d H ha.le
  refine cost_le ⟨m,⟨⟨hc,?_⟩,hs,ht.trans hab⟩,he.le⟩
  intro j hj hj' a b
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hab (lag_nonneg hj a b)) _)
    (hd j hj hj' a b)

theorem transfer (ha : 0 < α) :
    curve q .wt α ≤ curve q .sep α ∧ curve q .sep α ≤ curve q .bin α ∧
    curve q .bin α ≤ α * red .wt q 1 ⌈1/α⌉₊ := by
  refine ⟨le_of_tendsto_of_tendsto (curve_limit hq .wt ha) (curve_limit hq .sep ha) ?_,
    le_of_tendsto_of_tendsto (curve_limit hq .sep ha) (curve_limit hq .bin ha) ?_,?_⟩
  · filter_upwards [width_pos ha] with t ht
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (bin_transfer (t := t) hq ht).1) (Nat.cast_nonneg _)
  · filter_upwards [width_pos ha] with t ht
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (bin_transfer (t := t) hq ht).2.1) (Nat.cast_nonneg _)
  let u := ⌈1/α⌉₊
  have hu : 0 < u := Nat.ceil_pos.mpr (by positivity)
  have hp : 1 ≤ α*u := by rw [mul_comm]; exact (div_le_iff₀ ha).mp (Nat.le_ceil _)
  obtain ⟨p,_,hc⟩ := (red_spec (t := u) (m := .wt) hq Nat.one_pos).1
  refine (chain_cost _ hu Nat.one_pos (by simpa using hp) (.inr rfl) p hc
    (fun _ x y h => congrArg p (by simpa using h))).trans ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr hu)]
  nlinarith [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) (red .wt q 1 u))]

end InfoTheory.PaperProofs.LeeWeightFCLC.LP

/-! ## Facets -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

open Filter
open scoped Topology
variable {M T t : ℕ} {α : ℝ}

theorem even_curve (hq : 2 ≤ q) (he : 2 ∣ q) (d : Mode) (ha : 0 < α) :
    curve q d α = curve 2 d α / half q := by
  have hh : 0 < half q := by unfold half; omega
  have hh' : (0:ℝ) < half q := by exact_mod_cast hh
  rw [eq_div_iff hh'.ne',mul_comm]
  apply le_antisymm
  · apply ge_of_tendsto (curve_limit (q := 2) (by decide) d ha)
    filter_upwards [width_pos ha,eventually_ge_atTop 1] with n hT hn
    have h : ((half q*⌊α*n⌋₊:ℕ):ℝ) ≤ α * (↑(half q*n:ℕ):ℝ) := by
      push_cast
      linarith [mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ α*n)) hh'.le]
    have hu := lift_upper (m := d) (t := half q*n) hq
      (show half q ≤ half q * ⌊α*n⌋₊ by simpa using Nat.mul_le_mul_left (half q) hT)
    rw [Nat.mul_div_cancel_left _ hh,Nat.mul_add_div hh,Nat.div_eq_of_lt (by omega), add_zero] at hu
    have hl := (code_lower hq d (⌈2/α⌉₊+1) (Nat.mul_pos hh hn)
      (Nat.mul_pos hh hT) h).trans (Nat.cast_le.mpr hu)
    rw [scaledRate,le_div_iff₀ (Nat.cast_pos.mpr hn)]
    unfold curve
    push_cast at hl
    linarith
  · apply le_of_tendsto_of_tendsto (curve_limit (q := 2) (by decide) d ha)
      ((curve_limit hq d ha).const_mul _)
    filter_upwards [width_pos ha] with n hT
    unfold scaledRate
    rw [← mul_div_assoc,← Nat.cast_mul]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (even_lower hq he hT)) (by positivity)

def pairs (M : ℕ) := (M:ℝ)*(M-1)/2
def spans (M : ℕ) := (M:ℝ)*(M^2-1)/6
def splitSize (M : ℕ) := (↑(M/2:ℕ):ℝ) * ↑((M+1)/2:ℕ)
def across (i j : Fin M) := i.val < M/2 ∧ M/2 ≤ j.val
instance (i j : Fin M) : Decidable (across i j) := by unfold across; infer_instance

theorem total_add (f g : Fin M → Fin M → ℝ) :
    total (fun i j => f i j + g i j) = total f + total g := by
  simp only [total,ite_add_zero,← sum_add_distrib]

theorem total_mul (a : ℝ) (f : Fin M → Fin M → ℝ) :
    total (fun i j => a*f i j) = a*total f := by
  simp only [total,mul_sum,mul_ite,mul_zero]

theorem total_one (M : ℕ) : total (fun _ _ : Fin M => 1) = pairs M := by
  have h := total_add (fun _ _ : Fin M => 1) (fun i j => 0+(i.val:ℝ)-j.val)
  simp only [show ∀ i j : Fin M, (1:ℝ)+(0+i.val-j.val) = 1+i.val-j.val by intros;ring,
    total_cost] at h
  unfold pairs; linarith

theorem total_span (M : ℕ) :
    total (fun i j : Fin M => 0+(i.val:ℝ)-j.val) = -spans M := by
  rw [total_cost,spans];ring

theorem total_cross (M : ℕ) :
    total (fun i j : Fin M => if across i j then 1 else 0) = splitSize M := by
  let A := univ.filter (fun i : Fin M => i.val < M/2)
  have ha : A.card = M/2 := by
    apply card_eq_of_equiv_fin
    exact ⟨fun i => ⟨i.val.val,(mem_filter.mp i.property).2⟩,
      fun i => ⟨⟨i.val,by omega⟩,mem_filter.mpr ⟨mem_univ _, i.isLt⟩⟩,
      fun i => rfl, fun i => rfl⟩
  have hb : (univ.filter (fun j : Fin M => M/2 ≤ j.val)).card = (M+1)/2 := by
    have h : univ.filter (fun j : Fin M => M/2 ≤ j.val) = Aᶜ := by
      ext; simp [A]
    rw [h,card_compl,ha,Fintype.card_fin]; omega
  have hx (i j : Fin M) : (if i < j then if across i j then (1:ℝ) else 0 else 0) =
      (if i.val < M/2 then (1:ℝ) else 0)*(if M/2 ≤ j.val then 1 else 0) := by
    unfold across
    split_ifs <;> first | norm_num;done | omega
  unfold A at ha
  simp only [total,hx,← mul_sum,← sum_mul,sum_boole,ha,hb,splitSize]

theorem diameter (q M : ℕ) [NeZero q] : optimumSum q M ≤ half q * pairs M := by
  obtain ⟨x,hx⟩ := (sturmian (q := q) (M := M)).1
  rw [← hx, ← total_one,← total_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · rw [mul_one]; exact Nat.cast_le.mpr (lee_bound _)
  · exact le_rfl

theorem odd_gain (hq : 2 ≤ q) (ho : q%2 = 1) (hM : 3 ≤ M) :
    half q * splitSize M < optimumSum q M := by
  let x (i : Fin M) : ZMod q :=
    if i.val < M/2 then 0 else if i.val = M-1 then ↑(half q+1:ℕ) else ↑(half q)
  refine lt_of_lt_of_le ?_ (sturmian.2 (show pairSum x ∈ Set.range pairSum from ⟨_,rfl⟩))
  rw [← total_cross,← total_mul]
  have hx (i j : Fin M) (h : across i j) : lee (x i-x j) = half q := by
    rw [lee_symm]
    simp only [x,ite_eq_left h.1,ite_eq_right (not_lt.mpr h.2),sub_zero]
    unfold lee half
    split <;> rw [ZMod.val_natCast_of_lt (by omega)] <;> omega
  have hl (i j : Fin M) :
      (if i < j then (half q : ℝ)*(if across i j then 1 else 0) else 0) ≤
      if i < j then (lee (x i-x j):ℝ) else 0 := by
    split
    · by_cases h : across i j
      · simp [h,hx i j h]
      · simp [h]
    · exact le_rfl
  let i : Fin M := ⟨M-2,by omega⟩
  let j : Fin M := ⟨M-1,by omega⟩
  refine sum_lt_sum (fun i _ => sum_le_sum fun j _ => hl i j)
    ⟨i,mem_univ _,sum_lt_sum (fun j _ => hl i j) ⟨j,mem_univ _,?_⟩⟩
  have hij : i < j := by unfold i j; simp; omega
  have hi : ¬i.val < M/2 := by unfold i; simp; omega
  have hj : ¬M-1 < M/2 := by omega
  have hn : i.val ≠ M-1 := by unfold i; simp;omega
  have he : j.val = M-1 := rfl
  simp only [hij,ite_true,across,hi,false_and,ite_false,mul_zero,x,hj,hn,he]
  rw [lee_symm,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
  have h1 : (1:ZMod q).val = 1 := by simpa using ZMod.val_natCast_of_lt (by omega : 1 < q)
  exact Nat.cast_pos.mpr (by unfold lee;rw [h1];omega)

end InfoTheory.PaperProofs.LeeWeightFCLC.LP
