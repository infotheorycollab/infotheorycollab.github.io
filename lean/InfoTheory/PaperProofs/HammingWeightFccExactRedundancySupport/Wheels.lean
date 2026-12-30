import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Limits

/-!
# Rational separable mixtures

Adapt the orbit counting of SymbolPairFCCSupport.Facets to binary,
bin-constant words. Include a thermometer loop of mass A/D. Each binary
cycle has mass n·weight/D shared by all n rotations. A common denominator
avoids rational arithmetic in the kernel checks.
-/

noncomputable section
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Wheels
open InfoTheory.PaperProofs.SymbolPairFCC Finset
open scoped Classical

structure Wheel where
  n : ℕ
  code : ℕ
  weight : ℕ

def Wheel.digit (w : Wheel) (i : ℕ) := w.code.testBit (i%w.n)
def Wheel.phase (w : Wheel) : Phase := fun i _ => (w.digit i,false)
def Wheel.score (w : Wheel) (h : ℕ) :=
  w.weight*((List.range w.n).map fun i =>
    if w.digit i = w.digit (i+h) then (0:ℕ) else 1).sum
def totalMass (L : List Wheel) := (L.map fun w => w.weight*w.n).sum
def totalScore (L : List Wheel) (h : ℕ) := (L.map fun w => w.score h).sum

abbrev Accurate (L : List Wheel) (H D A B : ℕ) :=
  A + totalMass L = B ∧ ∀ i : Fin H, 2*D ≤ A*(i.val+1) + totalScore L (i.val+1)

theorem digit_score (w : Wheel) (i h : ℕ) (a b : Bool) :
    disagreement (w.phase i a) (w.phase (i+h) b) =
      ((if w.digit i = w.digit (i+h) then (0:ℕ) else 1):ℝ) := by
  simp [disagreement,Wheel.phase,apply_ite]

theorem wheel_flow (L : List Wheel) (H D A : ℕ) :
    ∃ m : Flow H, Circulation m ∧
      (∀ w, ¬Allowed .sep w → m w = 0) ∧ value m (indicator .sep) = A/(D:ℝ) ∧
      value m (fun _ => 1) = (A+totalMass L : ℕ) / (D:ℝ) ∧
      ∀ h ≤ H, ∀ a b, value m (fun w => point w h a b) =
        ((if a=b then 0 else A : ℕ)+totalScore L h:ℕ) / (D:ℝ) := by
  induction L with
  | nil =>
    let k := A/(D:ℝ)
    let m := orbit thermostat 1 H
    have hm := orbit_balanced thermostat 1 H (fun _ => rfl)
    have ev (g : Windows H → ℝ) :
        value (fun w => k*m w) g = k*value m g := by
      simp only [value, mul_sum, mul_assoc]
    refine ⟨fun w => k*m w, ⟨fun w => mul_nonneg (by unfold k; positivity) (hm.1 w),
      fun g => ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [ev,ev,hm.2]
    · intro w hw
      have h : window thermostat 0 H ≠ w := by
        rintro rfl
        exact hw ⟨fun _ _ => rfl,Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩)⟩
      simp [m,orbit,h]
    · have ht : Therm (window thermostat 0 H) := fun _ _ => rfl
      rw [ev,eval_orbit,sum_range_one]
      simp [indicator,ht,k]
    · rw [ev]
      simp [m,eval_orbit,k,totalMass]
    · intro h hh a b
      rw [ev]
      by_cases he : a=b <;> simp [m,eval_orbit,k,totalScore,point,disagreement,
        window,thermostat,he]
  | cons w L ih =>
    obtain ⟨m,hm,hz,ht,hc,hs⟩ := ih
    have ho := orbit_balanced w.phase w.n H (fun i => by
      funext a; simp [Wheel.phase, Wheel.digit])
    let k := w.weight / (D:ℝ)
    let M : Flow H := fun x => k * orbit w.phase w.n H x + m x
    have hv (g : Windows H → ℝ) :
        value M g = k * value (orbit w.phase w.n H) g + value m g := by
      simp only [M,value, add_mul, sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine ⟨M, ⟨fun x => add_nonneg (mul_nonneg (by unfold k; positivity) (ho.1 x)) (hm.1 x),
      fun g => ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hv,hv,ho.2 g,hm.2 g]
    · intro v he
      have hn (i : ℕ) : window w.phase i H ≠ v := by
        rintro rfl
        exact he ⟨fun _ _ => rfl,Or.inr (Or.inl fun _ => rfl)⟩
      simp [M,orbit,hn,hz v he]
    · have hb (i : ℕ) : BinEdge (window w.phase i H) := fun _ => rfl
      rw [hv,ht,eval_orbit]
      simp only [indicator_zero _ (hb _),sum_const_zero,mul_zero,zero_add]
    · rw [hv,hc,eval_orbit]
      simp [totalMass,k]
      ring
    · intro h hh a b
      rw [hv,hs h hh,eval_orbit]
      simp only [point,window,Fin.val_zero,Nat.add_zero,min_eq_left hh,digit_score]
      have ht : (List.range w.n).toFinset = range w.n := by ext; simp
      rw [← ht, List.sum_toFinset _ List.nodup_range]
      simp [totalScore,Wheel.score,k,Function.comp_def]
      ring

theorem bound {H D A B : ℕ} {α C : ℝ} (L : List Wheel)
    (hd : 0 < D) (ha : 0 < α) (hh : 2/α < H)
    (he : α = A/(D:ℝ)) (hc : C = B/(D:ℝ)) (h : Accurate L H D A B) :
    curve .sep α ≤ C := by
  obtain ⟨m,hm,hz,ht,hc',hs⟩ := wheel_flow L H D A
  rw [curve_eq .sep ha hh]
  refine cost_le ⟨m,⟨⟨hm,?_⟩,hz,ht.le.trans he.ge⟩,by rw [hc',h.1,hc]⟩
  intro j hj hj' a b
  have ht' := h.2 ⟨j-1,by omega⟩
  simp only [Nat.sub_add_cancel hj] at ht'
  have hx : 2*(D:ℝ) ≤ A*(j:ℝ)+(totalScore L j:ℝ) := by exact_mod_cast ht'
  rw [hs j hj' a b,he]
  have hp : (0:ℝ) < D := by positivity
  cases a <;> cases b <;> simp [lag,bit] <;> field_simp <;> linarith

def knot0 : List Wheel := [
  ⟨2, 0x2, 1⟩]

theorem upper0 : curve .sep (1/1) ≤ 2/1 := by
  apply bound (H := 3) (D := 2) (A := 2) (B := 4) knot0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  decide +kernel

def knot1 : List Wheel := [
  ⟨2, 0x2, 1⟩,
  ⟨4, 0xc, 2⟩,
  ⟨5, 0x14, 2⟩]

theorem upper1 : curve .sep (1/4) ≤ 11/4 := by
  apply bound (H := 9) (D := 8) (A := 2) (B := 22) knot1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  decide +kernel

def knot2 : List Wheel := [
  ⟨2, 0x2, 32⟩,
  ⟨4, 0xc, 39⟩,
  ⟨6, 0x38, 20⟩,
  ⟨6, 0x34, 22⟩,
  ⟨7, 0x54, 12⟩,
  ⟨8, 0xb4, 18⟩]

theorem upper2 : curve .sep (1/8) ≤ 73/24 := by
  apply bound (H := 17) (D := 240) (A := 30) (B := 730) knot2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  decide +kernel

def knot3 : List Wheel := [
  ⟨8, 0xf, 57⟩,
  ⟨14, 0x6ab, 68⟩,
  ⟨14, 0xacb, 150⟩,
  ⟨14, 0xb33, 166⟩,
  ⟨16, 0x1697, 172⟩,
  ⟨16, 0x171b, 76⟩,
  ⟨16, 0x1aa7, 166⟩,
  ⟨16, 0x2cd3, 9⟩]

theorem upper3 : curve .sep (3/40) ≤ 129/40 := by
  apply bound (H := 27) (D := 4000) (A := 300) (B := 12900) knot3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  decide +kernel

def knot4 : List Wheel := [
  ⟨2, 0x1, 2⟩,
  ⟨4, 0x3, 12⟩,
  ⟨8, 0x2d, 3⟩,
  ⟨10, 0xad, 4⟩,
  ⟨10, 0xb3, 4⟩,
  ⟨12, 0x2cd, 6⟩,
  ⟨28, 0xe1d478a, 6⟩]

theorem upper4 : curve .sep (1/20) ≤ 67/20 := by
  apply bound (H := 41) (D := 120) (A := 6) (B := 402) knot4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  decide +kernel

def knot5 : List Wheel := [
  ⟨6, 0x38, 3620⟩,
  ⟨10, 0x3e0, 810⟩,
  ⟨10, 0x364, 2240⟩,
  ⟨14, 0x3334, 968⟩,
  ⟨32, 0xb4cb4b34, 2115⟩,
  ⟨32, 0xea8f1570, 3213⟩,
  ⟨32, 0xdc4f23b0, 1126⟩,
  ⟨32, 0xf1971670, 0⟩,
  ⟨22, 0x2d4cd4, 4066⟩,
  ⟨30, 0x359394d8, 2514⟩,
  ⟨32, 0xe58e9568, 778⟩,
  ⟨42, 0x3b15c8f23b0, 1920⟩,
  ⟨94, 0x35939539358b94d8d58d94e8, 284⟩]

theorem upper5 : curve .sep (1694/42211) ≤ 144045/42211 := by
  apply bound (H := 50) (D := 168844) (A := 6776) (B := 576180) knot5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  decide +kernel

def knot6 : List Wheel := [
  ⟨6, 0x38, 430959⟩,
  ⟨10, 0x3e0, 84255⟩,
  ⟨10, 0x364, 364554⟩,
  ⟨14, 0x3334, 151110⟩,
  ⟨32, 0xb4cb4b34, 241523⟩,
  ⟨32, 0xea8f1570, 434710⟩,
  ⟨32, 0xdc4f23b0, 326717⟩,
  ⟨32, 0xf1971670, 29130⟩,
  ⟨22, 0x2d4cd4, 643644⟩,
  ⟨30, 0x359394d8, 271752⟩,
  ⟨32, 0xe58e9568, 195900⟩,
  ⟨42, 0x3b15c8f23b0, 129372⟩,
  ⟨94, 0x35939539358b94d8d58d94e8, 6489⟩]

theorem upper6 : curve .sep (451205/11380207) ≤ 38871736/11380207 := by
  apply bound (H := 51) (D := 22760414) (A := 902410) (B := 77743472) knot6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  decide +kernel

def knot7 : List Wheel := [
  ⟨6, 0x38, 5489446⟩,
  ⟨10, 0x3e0, 1117218⟩,
  ⟨14, 0x3334, 2716068⟩,
  ⟨10, 0x364, 4684272⟩,
  ⟨10, 0x14b, 615206⟩,
  ⟨32, 0xa971a716, 2638808⟩,
  ⟨32, 0x478ab875, 5992763⟩,
  ⟨32, 0xc4f23b0d, 4873706⟩,
  ⟨32, 0xce1e32e2, 479250⟩,
  ⟨32, 0xd32d2cd2, 3322560⟩,
  ⟨30, 0x26c6b272, 3068782⟩,
  ⟨22, 0x1a5665, 8325522⟩,
  ⟨42, 0x391e4761d8a, 1354208⟩,
  ⟨94, 0x26c6ac6ca746b272a726b172, 174234⟩]

theorem upper7 : curve .sep (6075017/153609736) ≤ 74970363/21944248 := by
  apply bound (H := 51) (D := 307219472) (A := 12150034) (B := 1049585082) knot7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  decide +kernel

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Wheels
end
