module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Transport

@[expose] public section
noncomputable section

/-! ## Reserve -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve
open Schedule Stage Encode
variable {n B : ℕ} (A : Data n) {s t e b : ℝ}

def margin (e b : ℝ) := 8*b/e
def total (e b s : ℝ) := (∑ i, Stage.weight A.x s i) + margin e b * Schedule.p A s
def padded (e b s : ℝ) (i : Fin n) := Stage.weight A.x s i + margin e b * Schedule.p A s / n
def debit (e b : ℝ) := 2*(1-8*e)*b
def budget (e b s : ℝ) := (n:ℝ)*f A s + margin e b*Real.log (1+s*A.x A.peak)
def next (e b s : ℝ) := max 0 (s-debit e b/total A e b s)

structure Size (n : ℕ) (e b : ℝ) : Prop where
  eps : 0 < e
  small : e ≤ 1/20
  logB : 1 ≤ b
  rank : margin e b ≤ n

theorem basic (ht : 0 ≤ t) (hs : t ≤ s) (i : Fin n) :
    Stage.weight A.x s i ≤ Stage.weight A.x t i ∧
    Stage.weight A.x t i - Stage.weight A.x s i = (s-t)*Stage.weight A.x s i*Stage.weight A.x t i ∧
    (s-t)*Stage.weight A.x s i ≤ Real.log (1+s*A.x i)-Real.log (1+t*A.x i) := by
  have hi := A.pos i
  have hz := ht.trans hs
  have ha : 0 < 1+s*A.x i := by positivity
  have hc : 0 < 1+t*A.x i := by positivity
  unfold Stage.weight
  refine ⟨div_le_div_of_nonneg_left hi.le hc (by nlinarith),by field_simp;ring,?_⟩
  have hl := Real.log_le_sub_one_of_pos (div_pos hc ha)
  rw [Real.log_div hc.ne' ha.ne'] at hl
  calc
    _ = 1-(1+t*A.x i)/(1+s*A.x i) := by field_simp;ring
    _ ≤ _ := by linarith

variable (h : Size n e b)
namespace Size
variable {A}
include h

theorem debit_pos : 0 < debit e b := by
  have hb : 0 < b := by linarith [h.logB]
  have hs : 0 < 1-8*e := by linarith [h.small]
  unfold debit;positivity

theorem margin_pos : 0 < margin e b := by
  have hb : 0 < b := by linarith [h.logB]
  have he := h.eps
  unfold margin;positivity

end Size

include h

theorem pad (hs : 0 ≤ s) :
    (∀ i, 0 ≤ padded A e b s i) ∧
    (∑ i, padded A e b s i) = total A e b s ∧
    (∀ i, 4*b/e*padded A e b s i ≤ ∑ j, padded A e b s j) ∧
    0 < total A e b s := by
  have hn : 0 < (n:ℝ) := by linarith [A.dim]
  have hp : 0 < Schedule.p A s := positive A hs _
  have hm := h.margin_pos
  have hv := Finset.sum_nonneg (s:=Finset.univ) fun i _ => (positive A hs i).le
  have hz : (∑ i, padded A e b s i) = total A e b s := by
    simp [padded,total,Finset.sum_add_distrib,mul_div_cancel₀ _ hn.ne']
  refine ⟨fun i => add_nonneg (positive A hs i).le (by positivity),hz,?_,
    add_pos_of_nonneg_of_pos hv (by positivity)⟩
  intro i
  have hh : margin e b * Schedule.p A s / n ≤ Schedule.p A s :=
    (div_le_iff₀ hn).mpr ((mul_le_mul_of_nonneg_right h.rank hp.le).trans_eq (mul_comm _ _))
  rw [hz,padded,total,show 4*b/e = margin e b/2 by unfold margin;ring]
  nlinarith [Schedule.maximum A hs i]

theorem drop (ht : 0 ≤ t) (hs : t ≤ s) :
    (s-t)*total A e b s ≤ budget A e b s-budget A e b t := by
  have hn : 0 < (n:ℝ) := by linarith [A.dim]
  rw [budget,budget,f,f,mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne',total,mul_add,Finset.mul_sum]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (basic A ht hs i).2.2
  rw [Finset.sum_sub_distrib] at hh
  unfold Schedule.p
  linarith [mul_le_mul_of_nonneg_left (basic A ht hs A.peak).2.2 h.margin_pos.le]

theorem movement (hs : 0 ≤ s) :
    0 ≤ next A e b s ∧ next A e b s ≤ s ∧
    (s-next A e b s)*total A e b s ≤ debit e b ∧
    (0 < next A e b s → debit e b ≤ budget A e b s-budget A e b (next A e b s)) := by
  have hp := (pad A h hs).2.2.2
  have hh := h.debit_pos
  unfold next
  refine ⟨le_max_left _ _,max_le hs (sub_le_self _ (by positivity)),?_,?_⟩
  · rw [←le_div_iff₀ hp]
    linarith [le_max_right (0:ℝ) (s-debit e b/total A e b s)]
  intro ht
  have hx : 0 ≤ s-debit e b/total A e b s := by grind
  rw [max_eq_right hx]
  refine le_trans ?_ (drop A h hx (sub_le_self _ (by positivity)))
  rw [sub_sub_cancel,div_mul_cancel₀ _ hp.ne']

theorem step_size (ht : 0 ≤ t) (hs : t ≤ s)
    (hd : (s-t)*total A e b s ≤ debit e b) :
    (s-t)*total A e b t ≤ (1+e)*debit e b := by
  have hp := h.margin_pos
  have hl := h.debit_pos
  have he := h.eps
  have hb : 0 < b := by linarith [h.logB]
  have hh (i) : (s-t)*Stage.weight A.x s i ≤ e/2 := by
    have hx := Finset.sum_nonneg (s:=Finset.univ) fun j _ => (positive A (ht.trans hs) j).le
    have hm := mul_le_mul_of_nonneg_left (Schedule.maximum A (ht.trans hs) i) hp.le
    have hv : margin e b * Stage.weight A.x s i ≤ total A e b s := hm.trans (le_add_of_nonneg_left hx)
    have hg := (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hs)).trans hd
    apply le_of_mul_le_mul_left _ hp
    have hi : margin e b*(e/2) = 4*b := by unfold margin;field_simp;ring
    rw [hi]
    unfold debit at hg
    linarith [mul_pos he hb]
  have hw (i) : (1-e/2)*Stage.weight A.x t i ≤ Stage.weight A.x s i := by
    linarith [(basic A ht hs i).2.1,mul_le_mul_of_nonneg_right (hh i) (positive A ht i).le]
  have hv : (1-e/2)*total A e b t ≤ total A e b s := by
    rw [total,total,mul_add,Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i _ => hw i) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hw _) hp.le
  have hn : 0 < 1-e/2 := by linarith [h.small]
  apply le_of_mul_le_mul_left _ hn
  have hi : 1 ≤ (1-e/2)*(1+e) := by nlinarith [h.small]
  linarith [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hs),mul_le_mul_of_nonneg_right hi hl.le]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve

/-! ## Gain -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve
open Schedule Stage Encode Stage.Pivot
variable {n B : ℕ} (A : Data n) {s t e b : ℝ}

theorem loss_step (ht : 0 ≤ t) (hs : t ≤ s) (r : Vec n) :
    quad (Stage.weight A.x t) r-quad (Stage.weight A.x s) r ≤
      (s-t)*Stage.norm (Stage.weight A.x t) r ^2 := by
  rw [Stage.norm,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),quad,quad,
    ←Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←sub_mul,(basic A ht hs i).2.1,mul_pow,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [mul_assoc,sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (basic A ht hs i).1 (positive A ht i).le) (sub_nonneg.mpr hs)

theorem identity (w r z : Vec n) (a : ℝ) :
    quad w (fun i => r i-a*z i) =
      quad w r-2*a*(∑ i, w i*r i*z i)+a^2*quad w z := by
  unfold quad
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable (h : Size n e b)
include h

theorem available (ht : 0 ≤ t) (U : Rotation n) (r : Vec n)
    (hr : 0 < Stage.norm (Stage.weight A.x t) r)
    {Z : Fin B → Vec n} (hz : Star₁ Z Finset.univ e b) :
    ∃ i, let z := Block.frame U (Z i)
         (1+2*e)*(√(debit e b)*Stage.norm (Stage.weight A.x t) r) ≤
            ∑ j, Stage.weight A.x t j*r j*z j ∧
          quad (Stage.weight A.x t) z ≤ (1+2*e)*total A e b t := by
  have hn : 0 < (n:ℝ) := by linarith [A.dim]
  obtain ⟨hw,hs,hh,hp⟩ := pad A h ht
  have hm : 0 < avg (padded A e b t) := by rw [avg,hs];exact div_pos hp hn
  have hu := unit_direction (U:=U) hr
  obtain ⟨i,_,hx,hy⟩ := hz _ _ hu (trace_test U hw hn hm)
    (rank_test U hw hn hm h.eps (by linarith [h.logB]) hh _ hu)
  have hd := h.debit_pos
  refine ⟨i,?_,?_⟩
  · rw [xi_eq] at hx
    have hi := (le_div_iff₀ (Real.sqrt_pos.mpr hd)).mp hx.1
    linarith [(le_div_iff₀ hr).mp hi,
      mul_pos h.eps (mul_pos (Real.sqrt_pos.mpr hd) hr)]
  rw [score_eq U hw hn hm,div_le_iff₀ hm,Stage.energy,avg,avg,hs,←mul_div_assoc,
    div_le_div_iff_of_pos_right hn] at hy
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) hy
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (div_nonneg (mul_nonneg h.margin_pos.le (positive A ht _).le) hn.le)) (sq_nonneg _)

theorem controlled (ht : 0 ≤ t) (hs : t ≤ n) (hi : (n:ℝ)/2 ≤ ∑ i, A.x i) :
    1 ≤ 6*n*total A e b t ∧ total A e b t ≤ 4*(n:ℝ)^2 := by
  have hn := A.dim
  have hx (i) : A.x i ≤ 2*n := (Finset.single_le_sum
    (f:=A.x) (fun j _ => (A.pos j).le) (Finset.mem_univ i)).trans A.tr
  have hp (i) : Stage.weight A.x t i ≤ A.x i :=
    div_le_self (A.pos _).le (le_add_of_nonneg_right (mul_nonneg ht (A.pos i).le))
  have hq (i) : A.x i ≤ 3*(n:ℝ)^2*Stage.weight A.x t i := by
    have hw : 1+t*A.x i ≤ 3*(n:ℝ)^2 := by nlinarith [mul_le_mul hs (hx i) (A.pos _).le (by linarith)]
    have := A.pos i
    rw [Stage.weight,←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (A.x i)]
    exact mul_le_mul_of_nonneg_right hw this.le
  have hl := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hq i
  rw [←Finset.mul_sum] at hl
  have hv : (∑ i, Stage.weight A.x t i) ≤ 2*n :=
    (Finset.sum_le_sum fun i _ => hp i).trans A.tr
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by linarith)
    unfold total
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ))
      (mul_nonneg h.margin_pos.le (show 0 ≤ Schedule.p A t from (positive A ht _).le))]
  unfold total Schedule.p
  nlinarith [mul_le_mul h.rank ((hp _).trans (hx A.peak)) (positive A ht _).le
    (show 0 ≤ (n:ℝ) by positivity)]

theorem amplitude (ht : 0 ≤ t) (hs : t ≤ s) (hs' : s ≤ n)
    (hi : (n:ℝ)/2 ≤ ∑ i, A.x i) (hn : 16 ≤ (n:ℝ)) (r : Vec n)
    (hr : quad (Stage.weight A.x s) r ≤ 2*(n:ℝ)^2)
    (hd : (s-t)*total A e b s ≤ debit e b) :
    √(debit e b)*Stage.norm (Stage.weight A.x t) r / total A e b t ≤ (n:ℝ)^6 := by
  have he := h.eps
  have hm := h.margin_pos
  have hb := h.logB
  have hl : debit e b ≤ n := by
    refine le_trans ?_ h.rank
    rw [debit,margin,le_div_iff₀ he]
    nlinarith [mul_le_mul_of_nonneg_right h.small (by linarith : 0 ≤ b),mul_nonneg (sq_nonneg e)
      (by linarith : 0 ≤ b)]
  have ht' := (pad A h ht).2.2.2
  have hu := (controlled A h ht (hs.trans hs') hi).1
  have hx (i) : Stage.weight A.x t i ≤ 2*Stage.weight A.x s i := by
    have hg : (s-t)*Stage.weight A.x s i ≤ 1/2 := by
      have hv := Finset.sum_nonneg (s:=Finset.univ) fun j _ => (positive A (ht.trans hs) j).le
      have hh := mul_le_mul_of_nonneg_left (Schedule.maximum A (ht.trans hs) i) hm.le
      have hz : margin e b*Stage.weight A.x s i ≤ total A e b s := hh.trans (le_add_of_nonneg_left hv)
      have hy := (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hs)).trans hd
      apply le_of_mul_le_mul_left _ hm
      have hb' : debit e b ≤ margin e b/2 := by
        unfold debit margin;field_simp
        nlinarith [mul_le_mul_of_nonneg_right h.small (by linarith : 0 ≤ b),mul_nonneg (sq_nonneg e)
          (by linarith : 0 ≤ b)]
      linarith
    linarith [(basic A ht hs i).2.1,mul_le_mul_of_nonneg_right hg (positive A ht i).le]
  have hw : Stage.norm (Stage.weight A.x t) r ^2 ≤ 4*n*quad (Stage.weight A.x s) r := by
    rw [Stage.norm,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),quad,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hv : Stage.weight A.x t i ≤ 2*n := (div_le_self (A.pos _).le
      (le_add_of_nonneg_right (mul_nonneg ht (A.pos i).le))).trans
      ((Finset.single_le_sum (f:=A.x) (fun j _ => (A.pos j).le) (Finset.mem_univ i)).trans A.tr)
    rw [mul_pow,←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [mul_le_mul hv (hx i) (positive A ht i).le (by positivity)]
  have hg : √(debit e b)*Stage.norm (Stage.weight A.x t) r ≤ 3*(n:ℝ)^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt h.debit_pos.le]
    linarith [mul_le_mul hl (hw.trans (mul_le_mul_of_nonneg_left hr (by positivity)))
      (sq_nonneg _) (Nat.cast_nonneg _),pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 4]
  rw [div_le_iff₀ ht']
  refine hg.trans ?_
  have hz : 18*(n:ℝ)^3 ≤ (n:ℝ)^6 := by
    rw [show 6=3+3 from rfl,pow_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith [show (16:ℝ)^3 ≤ (n:ℝ)^3 by gcongr]) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 3*(n:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_right hz ht'.le]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve

/-! ## Rounded -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve
open Schedule Stage Encode Stage.Pivot
variable {n B : ℕ} (A : Data n) {s t e b : ℝ}

def slots (n : ℕ) := n^10+1
instance slots_pos (n : ℕ) : NeZero (slots n) := ⟨by unfold slots;omega⟩
def scalar (q : Fin (slots n)) := (q.val:ℝ)/(n:ℝ)^4
def width (n B : ℕ) := B*slots n
instance width_pos (n B : ℕ) [NeZero B] : NeZero (width n B) := by unfold width;infer_instance
def atom (Z : Fin B → Vec n) (j : Fin (width n B)) : Vec n :=
  let p := finProdFinEquiv.symm (show Fin (B*slots n) from j)
  scalar p.2 • Z p.1

theorem quantized {x : ℝ} (hn : 0 < (n:ℝ)) (hx : 0 ≤ x) (hu : x ≤ (n:ℝ)^6) :
    ∃ q : Fin (slots n), 0 ≤ scalar q ∧ (scalar q-x)^2 ≤ 1/(n:ℝ)^8 := by
  let j := ⌊x*(n:ℝ)^4⌋₊
  have hl : (j:ℝ) ≤ x*(n:ℝ)^4 := Nat.floor_le (by positivity)
  have hh : (j:ℝ) ≤ (n:ℝ)^10 :=
    hl.trans ((mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by ring))
  have hi : j < slots n := Nat.lt_succ_of_le (by exact_mod_cast hh)
  refine ⟨⟨j,hi⟩,by unfold scalar;positivity,?_⟩
  have hw : -1 ≤ (j:ℝ)-x*(n:ℝ)^4 := by
    have h := Nat.lt_floor_add_one (x*(n:ℝ)^4)
    unfold j;linarith
  change ((j:ℝ)/(n:ℝ)^4-x)^2 ≤ _
  rw [div_sub' (by positivity),div_pow,←pow_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

theorem frame_sub (U : Rotation n) (w z : Vec n) (a : ℝ) :
    Block.frame U (w-a • z) = fun i => Block.frame U w i-a*Block.frame U z i := by
  ext i
  simp [Block.frame]

variable (h : Size n e b)
include h
theorem one_step (ht : 0 ≤ t) (hs : t ≤ s) (hs' : s ≤ n)
    (hi : (n:ℝ)/2 ≤ ∑ i, A.x i) (hn : 16 ≤ (n:ℝ)) (U : Rotation n) (w : Vec n)
    (hr : quad (Stage.weight A.x s) (Block.frame U w) ≤ 2*(n:ℝ)^2)
    (hd : (s-t)*total A e b s ≤ debit e b)
    [NeZero B] {Z : Fin B → Vec n} (hz : Star₁ Z Finset.univ e b) :
    ∃ i, quad (Stage.weight A.x t) (Block.frame U (w-atom Z i)) ≤
      quad (Stage.weight A.x s) (Block.frame U w)+1/(n:ℝ)^4 := by
  let r := Block.frame U w
  let W := Stage.weight A.x t
  let D := Stage.norm W r
  let T := total A e b t
  have hp : 0 < (n:ℝ) := by linarith
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hT : 0 < T := (pad A h ht).2.2.2
  have hv : quad W r-quad (Stage.weight A.x s) r ≤ (s-t)*D^2 := loss_step A ht hs _
  by_cases hx : 0 < D
  case neg =>
    have he : D = 0 := by linarith
    rw [he] at hv
    refine ⟨finProdFinEquiv ((0:Fin B),(0:Fin (slots n))),?_⟩
    simp [atom,scalar]
    change quad W r ≤ quad (Stage.weight A.x s) r+_
    linarith [show 0 < ((n:ℝ)^4)⁻¹ by positivity]
  obtain ⟨j,hj,hk⟩ := available A h ht U r hx hz
  let z := Block.frame U (Z j)
  let y := √(debit e b)*D/T
  have hy : y*T = √(debit e b)*D := div_mul_cancel₀ _ hT.ne'
  have he := h.eps
  obtain ⟨q,hq,hdist⟩ := quantized hp (show 0 ≤ y by unfold y;positivity)
    (amplitude A h ht hs hs' hi hn r hr hd)
  let a := scalar q
  have h₁ : (1+2*e)*(y*T) ≤ ∑ i, W i*r i*z i := by rw [hy];exact hj
  have h₂ : quad W z ≤ (1+2*e)*T := hk
  have h₃ : (s-t)*D^2 ≤ (1+2*e)*y^2*T := by
    have hg : (y*T)^2 = debit e b*D^2 := by rw [hy,mul_pow,Real.sq_sqrt h.debit_pos.le]
    have ht' : (s-t)*T ≤ (1+2*e)*debit e b :=
      (step_size A h ht hs hd).trans (mul_le_mul_of_nonneg_right (by linarith) h.debit_pos.le)
    apply le_of_mul_le_mul_right _ hT
    linarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg D),congrArg (fun x => (1+2*e)*x) hg]
  have h₄ : (1+2*e)*T*(a-y)^2 ≤ 1/(n:ℝ)^4 := by
    refine le_trans (mul_le_mul (mul_le_mul (show 1+2*e ≤ 2 by linarith [h.small])
      (controlled A h ht (hs.trans hs') hi).2 hT.le (by norm_num)) hdist
        (sq_nonneg _) (by positivity)) ?_
    field_simp;nlinarith
  refine ⟨finProdFinEquiv (j,q),?_⟩
  simp only [atom,Equiv.symm_apply_apply,frame_sub]
  change quad W (fun i => r i-a*z i) ≤ quad (Stage.weight A.x s) r+_
  rw [identity]
  linarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a from hq),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg a)]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve

/-! ## Greedy -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve
open Schedule Stage Encode Stage.Pivot
variable {n B : ℕ} (A : Data n) (U : Rotation n) (Z : Fin B → Vec n)
  {s t e b : ℝ}

def row (s : ℝ) (w : Vec n) := quad (Stage.weight A.x s) (Block.frame U w)

theorem row_pos (hs : 0 ≤ s) (w : Vec n) : 0 ≤ row A U s w :=
  Finset.sum_nonneg (s:=Finset.univ) fun i _ => mul_nonneg (positive A hs i).le (sq_nonneg (Block.frame U w i))

theorem row_meas (s : ℝ) : Measurable (row A U s) := by
  unfold row quad Block.frame;fun_prop

def cost (t : ℝ) (i : Fin (width n B)) (w : Vec n) := row A U t (w-atom Z i)

variable [NeZero B]
def winner (t : ℝ) := Encode.choose (fun _ => Set.univ) (cost A U Z t)

theorem win_meas (t : ℝ) : Measurable (winner A U Z t) := by
  apply choose_measurable (fun _ => MeasurableSet.univ)
  exact fun i => (row_meas A U t).comp (measurable_id.sub measurable_const)

def tape (e b : ℝ) : (k : ℕ) → ℝ → Vec n → Fin k → Fin (width n B)
  | 0,_,_ => Fin.elim0
  | k+1,s,w =>
    let t := next A e b s
    let j := winner A U Z t w
    Fin.cons j (tape e b k t (w-atom Z j))

def playback {k : ℕ} (q : Fin k → Fin (width n B)) := ∑ i, atom Z (q i)
def residual (e b : ℝ) (k : ℕ) (s : ℝ) (w : Vec n) :=
  w-playback Z (tape A U Z e b k s w)

theorem rest (e b : ℝ) (k : ℕ) (s : ℝ) (w : Vec n) :
    let t := next A e b s
    let j := winner A U Z t w
    residual A U Z e b (k+1) s w =
      residual A U Z e b k t (w-atom Z j) := by
  simp [residual,playback,tape,Fin.sum_univ_succ,sub_add_eq_sub_sub]

theorem rest_meas (e b : ℝ) (k : ℕ) (s : ℝ) : Measurable (residual A U Z e b k s) := by
  induction k generalizing s with
  | zero => rw [show residual A U Z e b 0 s = id by ext w i;simp [residual,playback]];exact measurable_id
  | succ k ih =>
    rw [funext (rest A U Z e b k s)]
    exact (ih _).comp (measurable_id.sub (at_index (win_meas A U Z _)
      (g:=fun j (_ : Vec n) => atom Z j) (fun _ => measurable_const)))

variable (h : Size n e b)
include h

theorem walk (hn : 16 ≤ (n:ℝ)) (hi : (n:ℝ)/2 ≤ ∑ i, A.x i)
    (hz : Star₁ Z Finset.univ e b)
    (k : ℕ) (hs : 0 ≤ s) (hs' : s ≤ n)
    (hk : budget A e b s ≤ k*debit e b) (w : Vec n)
    (hw : row A U s w + k/(n:ℝ)^4 ≤ 2*(n:ℝ)^2) :
    row A U 0 (residual A U Z e b k s w) ≤ row A U s w + k/(n:ℝ)^4 := by
  induction k generalizing s w with
  | zero =>
    have ht : s = 0 := by
      have hm := drop A h (show 0 ≤ (0:ℝ) by norm_num) hs
      have hz : budget A e b 0 = 0 := by simp [budget,f]
      rw [hz] at hm
      push_cast at hk
      by_contra hh
      have hh' : 0 < s := lt_of_le_of_ne hs (Ne.symm hh)
      linarith [mul_pos hh' (pad A h hs).2.2.2]
    simp [ht,residual,playback]
  | succ k ih =>
    let t := next A e b s
    let j := winner A U Z t w
    obtain ⟨ht,ht',hd,hq⟩ := movement A h hs
    obtain ⟨i,hv⟩ := one_step A h ht ht' hs' hi hn U w
      ((le_add_of_nonneg_right (by positivity)).trans hw) hd hz
    have hh : row A U t (w-atom Z j) ≤ row A U s w+1/(n:ℝ)^4 :=
      (chosen (cost:=cost A U Z t) (ok:=fun _ => Set.univ) w
        (fun _ => row_pos A U ht _) i (Set.mem_univ _)).2.trans hv
    have hg : budget A e b t ≤ k*debit e b := by
      rcases ht.eq_or_lt with he|he
      · unfold t;rw [←he,show budget A e b 0 = 0 by simp [budget,f]]
        exact mul_nonneg (Nat.cast_nonneg _) h.debit_pos.le
      push_cast at hk
      unfold t;linarith [hq he]
    push_cast at hw ⊢
    rw [rest]
    unfold j t at hh
    rw [add_div] at hw ⊢
    refine (ih ht (ht'.trans hs') hg _ ?_).trans ?_
    · linarith
    linarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve

/-! ## Readout -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve
open Schedule Stage Encode Stage.Pivot
variable {n B k : ℕ} (A : Data n) (U : Rotation n) (Z : Fin B → Vec n)
  {s e b C : ℝ} {ν : Measure (Vec n)} [IsProbabilityMeasure ν]

def words (k : ℕ) : Finset (Vec n) := by
  classical
  exact Finset.univ.image (playback (k:=k) Z)

theorem words_bound : (words Z k).card ≤ (width n B)^k := by
  classical
  unfold words
  exact Finset.card_image_le.trans (by simp)

variable [NeZero B]
def error (e b : ℝ) (k : ℕ) (s : ℝ) (w : Vec n) :=
  if row A U s w ≤ (n:ℝ)^2 then residual A U Z e b k s w else w

theorem error_meas : Measurable (error A U Z e b k s) :=
  Measurable.ite (measurableSet_le (row_meas A U s) measurable_const)
    (rest_meas A U Z e b k s) measurable_id

theorem in_book (w : Vec n) :
    w-error A U Z e b k s w ∈ words Z k := by
  classical
  unfold words error
  split
  · rw [residual,sub_sub_cancel]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [sub_self]
  refine Finset.mem_image.mpr ⟨fun _ => finProdFinEquiv ((0:Fin B),(0:Fin (slots n))),
    Finset.mem_univ _,?_⟩
  simp [playback,atom,scalar]

theorem risk {y x : Vec n} (hν : Isotropic ν C) (hc : 3 ≤ C) (hp : 0 < (n:ℝ))
    (hy₀ : ∀ i, 0 ≤ y i) (hx₀ : ∀ i, 0 ≤ x i)
    (hw : avg y ≤ 2) (hx : avg x ≤ 2)
    {d : Vec n → ℝ} (hm : Measurable d) (hd₀ : ∀ w, 0 ≤ d w)
    (hgood : ∀ w, lossAt x U w ≤ n → d w ≤ lossAt x U w+1/n)
    (hbad : ∀ w, (n:ℝ) < lossAt x U w → d w ≤ lossAt y U w) :
    Integrable d ν ∧ (∫ w, d w ∂ν) ≤ avg x+5*C/n := by
  let g := lossAt x U
  let q := lossAt y U
  let u := fun w => g w+1/n+((q w)^2+(g w)^2)/(2*n)
  have hg (w) : 0 ≤ g w := nonneg_loss hx₀ U w
  have h₁ := hν.moment U y hy₀
  have h₂ := hν.moment U x hx₀
  have h₃ := hν.mean U x
  have hu : Integrable u ν := (h₃.1.add (integrable_const _)).add
    ((h₁.1.add h₂.1).div_const _)
  have hh (w) : d w ≤ u w := by
    unfold u
    rcases le_or_gt (g w) (n:ℝ) with hh|hv
    · exact (hgood w hh).trans (le_add_of_nonneg_right (by positivity))
    refine (hbad w hv).trans ?_
    have hl : q w ≤ ((q w)^2+(g w)^2)/(2*n) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (q w-n)]
    exact hl.trans (le_add_of_nonneg_left (add_nonneg (hg w) (by positivity)))
  have hd : Integrable d ν := hu.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hd₀ w)]
      exact hh w)
  refine ⟨hd,(integral_mono hd hu hh).trans ?_⟩
  unfold u q g
  rw [integral_add (show Integrable (fun w => lossAt x U w+1/n) ν from h₃.1.add (integrable_const _)) (show Integrable (fun w => (lossAt y U w^2+lossAt x U w^2)/(2*n)) ν from (h₁.1.add h₂.1).div_const _),
    integral_add h₃.1 (integrable_const _),integral_div,integral_div,integral_add h₁.1 h₂.1,h₃.2,
    integral_const,probReal_univ,one_smul]
  change avg x+_+_ ≤ avg x+_
  have hy : 0 ≤ avg x := div_nonneg (Finset.sum_nonneg fun j _ => hx₀ j) hp.le
  have hy' : 0 ≤ avg y := div_nonneg (Finset.sum_nonneg fun j _ => hy₀ j) hp.le
  rw [add_assoc,add_le_add_iff_left]
  field_simp
  nlinarith [h₁.2,h₂.2,mul_le_mul_of_nonneg_right (show avg x ^2 ≤ 4 by nlinarith)
    (show 0 ≤ C by linarith),mul_le_mul_of_nonneg_right (show avg y ^2 ≤ 4 by nlinarith)
      (show 0 ≤ C by linarith)]

theorem post (h : Size n e b) (hn : 16 ≤ (n:ℝ)) (hi : (n:ℝ)/2 ≤ ∑ i, A.x i)
    (hz : Star₁ Z Finset.univ e b) (hs : 0 ≤ s) (hs' : s ≤ n)
    (hk : budget A e b s ≤ k*debit e b) (ht : (k:ℝ) ≤ n)
    (hν : Isotropic ν C) (hc : 3 ≤ C) :
    let d := fun w => lossAt A.x U (error A U Z e b k s w)
    Integrable d ν ∧ (∫ w, d w ∂ν) ≤ distortion A.x s + 5*C/n := by
  intro d
  let x := Stage.weight A.x s
  have hp : 0 < (n:ℝ) := by linarith
  have hw : avg A.x ≤ 2 := (div_le_iff₀ hp).mpr A.tr
  have hx : avg x ≤ 2 := le_trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => div_le_self (A.pos i).le
      (le_add_of_nonneg_right (mul_nonneg hs (A.pos i).le))) hp.le) hw
  have hm : Measurable d := by
    have hh := error_meas (e:=e) (b:=b) (k:=k) (s:=s) A U Z
    unfold d lossAt quad Block.frame;fun_prop
  refine risk U hν hc hp (fun i => (A.pos i).le) (fun i => (positive A hs i).le)
    hw hx hm (fun w => nonneg_loss (fun i => (A.pos i).le) _ _) ?_ ?_
  · intro w hh
    have he : row A U s w = lossAt x U w*n := (div_mul_cancel₀ _ hp.ne').symm
    have hc' : row A U s w ≤ (n:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right hh hp.le]
    unfold d error
    rw [ite_eq_left hc']
    have hl : (k:ℝ)/(n:ℝ)^4 ≤ 1 := (div_le_iff₀ (by positivity)).mpr
      (by rw [one_mul];exact ht.trans (le_self_pow₀ (by linarith) (by decide : 4 ≠ 0)))
    have hv := walk A U Z h hn hi hz k hs hs' hk w (by nlinarith)
    rw [show row A U 0 = fun z => quad A.x (Block.frame U z) by
      funext z;rw [row,show Stage.weight A.x 0 = A.x by ext i;simp [Stage.weight]],he] at hv
    rw [lossAt,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith
  intro w hh
  have he : row A U s w = lossAt x U w*n := (div_mul_cancel₀ _ hp.ne').symm
  have hc' : ¬row A U s w ≤ (n:ℝ)^2 := by nlinarith [mul_lt_mul_of_pos_right hh hp]
  unfold d error
  rw [ite_eq_right hc']

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve

/-! ## Polynomial -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve
open Schedule Stage.Pivot
variable {n B : ℕ} {e L C δ : ℝ}

theorem rich (he : 0 < e) (hu : e ≤ 1/20) {a : ℝ} (ha : 6/e ≤ a) :
    ∀ᶠ n : ℕ in atTop,
      let B := polynomial a n
      (columns n B).real {Z | ¬Star₁ Z Finset.univ e (Real.log B)} ≤ Real.exp (-(n:ℝ)/8) := by
  have hp := (show 0 < 6/e by positivity).trans_le ha
  obtain ⟨k,hk⟩ := exists_nat_ge a
  filter_upwards [large 1,size_growth he,poly_large hp he hu,
    eventually_exp 2 k (by norm_num : (0:ℝ) < 1/4),
    eventually_exp 3 0 (by norm_num : (0:ℝ) < 1/8)]
    with n hn hv h₁ hq hx
  let B := polynomial a n
  have hn' : 0 < (n:ℝ) := by linarith
  have hl := Real.log_nonneg hn
  have hh := star_bound hn (Finset.univ : Finset (Fin B)) h₁ h₁
  rw [Finset.card_univ,Fintype.card_fin,mul_add] at hh
  have hs : (B:ℝ) ≤ Real.exp (1/4*n) := by
    have hh' : (B:ℝ) < Real.exp (a*Real.log n)+1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have hi : Real.exp (a*Real.log n) ≤ (n:ℝ)^k := by
      have hj := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hl)
      rwa [Real.exp_nat_mul,Real.exp_log hn'] at hj
    linarith [one_le_pow₀ hn (n:=k)]
  have ht : (B:ℝ)*Real.exp (-(n:ℝ)/2) ≤ Real.exp (-(n:ℝ)/4) := by
    refine (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp];linarith
  have hi := add_le_add ht (add_le_add (miss_decay he ha hn hv) (miss_decay he ha hn hv))
  refine le_trans ?_ (hh.trans (hi.trans ?_))
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro Z h h'
    apply h
    intro u P hu hp hq
    obtain ⟨j,hj,hv⟩ := h'.2.1 ⟨u,P,0,0⟩ (show First _ _ _ from ⟨hu,hp,hq,rfl,rfl⟩)
    simp only [pass,rule₁,Set.mem_ofPred_eq,add_zero,sub_zero] at hv
    have hd := zero_lt_one.trans_le h₁.center
    exact ⟨j,hj,⟨(le_div_iff₀ hd).mpr hv.1,(div_le_iff₀ hd).mpr hv.2.1⟩,hv.2.2.1⟩
  simp only [pow_zero,mul_one] at hx
  rw [show -(n:ℝ)/8 = 1/8*n + -(n:ℝ)/4 by ring,Real.exp_add]
  linarith [mul_le_mul_of_nonneg_right hx (Real.exp_pos (-(n:ℝ)/4)).le]

def atoms (e : ℝ) (n : ℕ) := polynomial (40/e) n
instance atoms_pos (e : ℝ) (n : ℕ) : NeZero (atoms e n) :=
  ⟨Nat.ne_of_gt (Nat.cast_pos.mp (poly_pos (40/e) n))⟩
def depth (L δ e : ℝ) (n : ℕ) :=
  ⌈n*(L+δ)/debit e (Real.log (atoms e n))⌉₊

structure Room (e δ : ℝ) (n : ℕ) : Prop extends Size n e (Real.log (atoms e n)) where
  dim : 16 ≤ (n:ℝ)
  logn : 1 ≤ Real.log n
  degree : 40*Real.log n ≤ e*Real.log (atoms e n)
  head : 1+margin e (Real.log (atoms e n))*(4*Real.log n) ≤ n*δ
  last : debit e (Real.log (atoms e n)) ≤ n*δ

theorem room (he : 0 < e) (hu : e ≤ 1/20) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Room e δ n := by
  let a := 40/e
  let c := 32*(a+1)/e
  have ha : 0 < a := by unfold a;positivity
  have hc : 0 < c := by unfold c;positivity
  filter_upwards [large 16,large (Real.exp 1),Sections.subpoly ((c+1)/δ) 2 zero_lt_one,
    Sections.subpoly c 2 zero_lt_one] with n hn ht hh hk
  have hp : 0 < (n:ℝ) := by linarith
  have hl := (Real.le_log_iff_exp_le hp).mpr ht
  have hl' : 0 ≤ Real.log n := by linarith
  have hr : 1 ≤ (Sections.last n:ℝ) := by
    unfold Sections.last;rw [Nat.cast_pow,Nat.cast_ofNat];exact one_le_pow₀ (by norm_num)
  rw [Real.rpow_one] at hh hk
  have hx := (le_mul_of_one_le_right
    (show 0 ≤ (c+1)/δ*(Real.log n)^2 by positivity) hr).trans hh
  rw [div_mul_eq_mul_div,div_le_iff₀ hd] at hx
  have hy := (le_mul_of_one_le_right (show 0 ≤ c*(Real.log n)^2 by positivity) hr).trans hk
  let b := Real.log (atoms e n)
  have hb : 40*Real.log n ≤ e*b := by
    have hv := poly_log (40/e) n
    rw [div_mul_eq_mul_div,div_le_iff₀ he] at hv
    unfold b atoms;linarith
  have hb' : 1 ≤ b := by nlinarith [show 0 < b by nlinarith]
  have hg : margin e b*(4*Real.log n) ≤ c*(Real.log n)^2 := by
    have hm : b ≤ (a+1)*Real.log n := by
      unfold b atoms a
      linarith [poly_upper (show 0 < 40/e by positivity) (by linarith : 1 ≤ (n:ℝ))]
    unfold c margin;field_simp
    nlinarith [mul_le_mul_of_nonneg_right hm hl']
  have hz : margin e b ≤ margin e b*(4*Real.log n) :=
    le_mul_of_one_le_right (by unfold margin;positivity) (by linarith)
  refine ⟨⟨he,hu,hb',hz.trans (hg.trans hy)⟩,hn,hl,hb,?_,?_⟩
  · change 1+margin e b*(4*Real.log n) ≤ _
    nlinarith
  have hw : debit e b ≤ margin e b := by
    rw [debit,margin,le_div_iff₀ he]
    nlinarith [mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ b),mul_nonneg (sq_nonneg e)
      (show 0 ≤ b by linarith)]
  refine (hw.trans hz).trans (hg.trans ?_)
  nlinarith

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve

/-! ## ReserveRate -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve
open Schedule Stage.Pivot Encode
variable {n k B : ℕ} {e L δ R : ℝ}

theorem stream :
    Stream.Prefix (fun _ : Fin k → Fin B => True) (Stream.serial Stream.idx) ∧
    ∀ x : Fin k → Fin B, (Stream.serial Stream.idx x).length = k*Stage.Pivot.width B := by
  refine ⟨fun hx hy h => ?_,fun x => ?_⟩
  · exact Stream.serial_prefix (p:=fun _ : Fin B => True) (send:=Stream.idx)
      (fun _ _ he => Stream.idx_prefix he) k (fun _ => trivial) (fun _ => trivial) h
  rw [Stream.serial_length]
  simp [Stream.idx]

theorem reserve_budget (h : Room e δ n) (A : Data n) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ n) (hf : f A s ≤ L+1/n) :
    budget A e (Real.log (atoms e n)) s ≤ depth L δ e n*debit e (Real.log (atoms e n)) := by
  let b := Real.log (atoms e n)
  have hn : 16 ≤ (n:ℝ) := h.dim
  have hp : 0 < (n:ℝ) := by linarith
  have hm : A.x A.peak ≤ 2*n :=
    (Finset.single_le_sum (f:=A.x) (fun i _ => (A.pos i).le) (Finset.mem_univ _)).trans A.tr
  have hh : Real.log (1+s*A.x A.peak) ≤ 4*Real.log n := by
    have := A.pos A.peak
    have hx : 1+s*A.x A.peak ≤ (n:ℝ)^4 := by
      nlinarith [mul_le_mul hs' hm this.le hp.le,
        mul_le_mul_of_nonneg_right (show 3 ≤ (n:ℝ)^2 by nlinarith) (sq_nonneg (n:ℝ))]
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hx
  refine le_trans (b:=(n:ℝ)*(L+δ)) ?_
    ((div_le_iff₀ h.toSize.debit_pos).mp (Nat.le_ceil _))
  rw [budget]
  have hl := mul_le_mul_of_nonneg_left hf hp.le
  rw [mul_add,mul_one_div,div_self hp.ne'] at hl
  linarith [mul_le_mul_of_nonneg_left hh h.toSize.margin_pos.le,h.head]

theorem charges (h : Room e δ n) (hL : 0 < L) (hd : 0 < δ) :
    let k := depth L δ e n
    let b := Real.log (atoms e n)
    (k:ℝ)*debit e b ≤ n*(L+2*δ) ∧
      k*Real.log n ≤ n*(L+2*δ) := by
  let b := Real.log (atoms e n)
  have hp := h.toSize.debit_pos
  have hg : 40*Real.log n ≤ e*b := h.degree
  have hb : 1 ≤ b := h.logB
  have hl : Real.log n ≤ debit e b := by
    unfold debit;nlinarith [mul_le_mul_of_nonneg_right h.small (show 0 ≤ b by linarith)]
  have hh := (Nat.ceil_lt_add_one (show 0 ≤ n*(L+δ)/debit e b by positivity)).le
  have hh' := mul_le_mul_of_nonneg_right hh hp.le
  rw [add_mul,one_mul,div_mul_cancel₀ _ hp.ne'] at hh'
  have ht : (depth L δ e n:ℝ)*debit e b ≤ n*(L+2*δ) := by
    unfold depth;unfold b at hh' ⊢
    linarith [h.last]
  exact ⟨ht,(mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans ht⟩

theorem rate (h : Room e δ n) (hL : 0 < L) (hd : 0 < δ)
    (hr : (1+e)*(L+2*δ) ≤ R*Real.log 2*(2*(1-8*e))) :
    (depth L δ e n:ℝ)*Stage.Pivot.width (width n (atoms e n)) ≤ n*R := by
  let b := Real.log (atoms e n)
  let k := depth L δ e n
  let W := width n (atoms e n)
  have hn := h.dim
  have hp : 0 < (n:ℝ) := by linarith
  have hw : 1 ≤ (W:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ W)
  have hl : 0 < Real.log 2 := by linarith [logtwo]
  have hx : Real.log W ≤ b+11*Real.log n := by
    have hz : (slots n:ℝ) ≤ (n:ℝ)^11 := by
      unfold slots;push_cast
      nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ (n:ℝ)^10 by positivity),
        one_le_pow₀ (show 1 ≤ (n:ℝ) by linarith) (n:=10)]
    rw [show (W:ℝ) = atoms e n*(slots n:ℝ) by unfold W width;push_cast;rfl,
      Real.log_mul (Nat.cast_pos.mpr (NeZero.pos _)).ne' (Nat.cast_pos.mpr (NeZero.pos _)).ne']
    have hh := Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) hz
    rw [Real.log_pow] at hh
    exact add_le_add_right (by simpa using hh) _
  have hh : (Stage.Pivot.width W:ℝ)*Real.log 2 ≤ (1+e)*b := by
    have hi := Stream.bits_bound W hw
    rw [← sub_le_iff_le_add,le_div_iff₀ hl] at hi
    change (_-_)*_ ≤ _ at hi
    unfold Stream.bitsFor at hi
    have hg : 40*Real.log n ≤ e*b := h.degree
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),h.logn]
  have hs : (k:ℝ)*debit e b ≤ n*(L+2*δ) := (charges h hL hd).1
  have ht : 0 < 2*(1-8*e) := by linarith [h.small]
  apply le_of_mul_le_mul_right _ (mul_pos hl ht)
  have he := h.eps
  change (k:ℝ)*Stage.Pivot.width W*_ ≤ _
  unfold debit at hs
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+e by positivity),
    mul_le_mul_of_nonneg_left hr hp.le,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ (k:ℝ)*(2*(1-8*e)) by positivity)]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve

/-! ## Universal -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve
open Schedule Stage.Pivot Encode
variable {n : ℕ} {e L δ R C T X : ℝ}


def eps (L δ : ℝ) := δ/(100*(L+1))

theorem tune (hL : 0 < L) (hd : 0 < δ) (hu : δ ≤ 1/8) :
    0 < eps L δ ∧ eps L δ ≤ 1/20 ∧ eps L δ ≤ 8*δ/24 ∧
    (1+eps L δ)*(L+2*δ) ≤ (L+7*scale*δ)/2*(2*(1-8*eps L δ)) := by
  have hh : eps L δ*(L+1) = δ/100 := by unfold eps;field_simp
  have he : 0 < eps L δ := by unfold eps;positivity
  have ha : eps L δ ≤ δ/100 := by nlinarith
  have hb : 1 ≤ scale := by unfold scale;linarith [logtwo]
  refine ⟨he,by linarith,by linarith,?_⟩
  have hg := mul_le_mul_of_nonneg_left hb (show 0 ≤ δ*(1-8*eps L δ) by
    exact mul_nonneg hd.le (by linarith))
  nlinarith

variable [NeZero n] (G : Jacobi.Covers δ X n)
  (Z : Fin (atoms e n) → Vec n) (V : Jacobi.View n)

def startAt (L : ℝ) :=
  start (G.input (G.address V)).A L δ (1/n)
def rem (L : ℝ) :=
  let I := G.input (G.address V)
  error I.A I.U Z e (Real.log (atoms e n)) (depth L δ e n) (startAt G V L)

theorem accuracy (h : Room e δ n) (hL : 0 < L) (hd : 0 < δ) (hu : δ ≤ 1/8)
    (he : e ≤ 8*δ/24) (hl : T+optimum T ≤ L) (hr : L+2*δ ≤ Real.log n)
    (hw : Schedule.high L δ ≤ n) (hp : 1/(2*(n:ℝ)) ≤ e)
    (hc : 3 ≤ C) (hy : 5*C/n ≤ δ)
    (hz : Star₁ Z Finset.univ e (Real.log (atoms e n)))
    {ν : Measure (Vec n)} [IsProbabilityMeasure ν] (hν : Isotropic ν C)
    {a : ℝ} (hx : Oracle V.x a T) :
    let d := fun w => lossAt V.x V.U (rem G Z V L w)
    Integrable d ν ∧ (∫ w, d w ∂ν) ≤ water V.x a+8*δ := by
  intro d
  let I := G.input (G.address V)
  let k := depth L δ e n
  let s := startAt G V L
  let q := fun w => lossAt I.A.x I.U (rem G Z V L w)
  have hn := hx.dim
  have hk : (k:ℝ) ≤ n := le_of_mul_le_mul_right
    ((charges h hL hd).2.trans (mul_le_mul_of_nonneg_left hr hn.le))
    (by linarith [h.logn] : 0 < Real.log n)
  obtain ⟨hs,hs',hf,hf'⟩ := starts I.A hL hd (by positivity : 0 < 1/(n:ℝ)) I.floor
  have hi : s ≤ n := hs'.trans hw
  have hk' := reserve_budget h I.A hs.le hi hf'
  obtain ⟨hq,hq'⟩ := post I.A I.U Z h.toSize h.dim I.tr hz hs.le hi hk' hk hν hc
  let c := (1-1/(2*(n:ℝ)))*(1-δ)
  have hc' : 0 < c := mul_pos (by field_simp;linarith [h.dim]) (by linarith)
  have hh (w) : d w ≤ q w / c := by
    rw [le_div_iff₀' hc']
    exact Jacobi.lower G V hd hu _
  have hm : Measurable d := by
    have hh : Measurable (rem G Z V L) := error_meas _ _ _
    unfold d lossAt quad Block.frame;fun_prop
  have hm' : Integrable d ν :=
    (hq.div_const c).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (show 0 ≤ d w from nonneg_loss V.nonneg _ _)]
      exact hh w)
  refine ⟨hm',(integral_mono hm' (hq.div_const _) hh).trans ?_⟩
  rw [integral_div,div_le_iff₀' hc']
  have hv := Jacobi.transfer G V hd hu hx (le_refl (0:ℝ)) hs (by simpa using hl.trans hf)
  obtain ⟨h₁,h₂⟩ := hx.bounds
  have h₃ := Jacobi.additive_margin ((Real.exp_pos _).le.trans h₁)
    (h₂.trans (Real.exp_le_one_iff.mpr (by linarith [hx.budget]))) h.eps he
    (by linarith) (show 5*C/n ≤ 8*δ/8 by linarith) (by positivity) hp
  rw [show 8*δ/8=δ by ring] at h₃
  refine hq'.trans (le_trans ?_ h₃)
  have hd' : 0 ≤ distortion I.A.x s :=
    div_nonneg (Finset.sum_nonneg fun j _ => (positive I.A hs.le j).le) hn.le
  exact add_le_add_left ((le_mul_of_one_le_left hd' (by linarith [h.eps] : 1 ≤ 1+3*e)).trans
    (mul_le_mul_of_nonneg_left hv (by linarith [h.eps]))) _

omit [NeZero n] in
theorem cardinal {k : ℕ} (h : (k:ℝ)*Stage.Pivot.width (width n (atoms e n)) ≤ n*R) :
    ((words Z k).card:ℝ) ≤ (2:ℝ)^(n*R) := by
  have hh := Stream.fits_nat (width n (atoms e n)) (width n (atoms e n)) le_rfl
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h)
  rw [←Nat.cast_mul,Real.rpow_natCast,mul_comm k,pow_mul]
  exact_mod_cast (words_bound Z (k:=k)).trans (Nat.pow_le_pow_left hh.le _)

def Succeeds (L T R C : ℝ) :=
  let k := depth L δ e n
  (k:ℝ)*Stage.Pivot.width (width n (atoms e n)) ≤ n*R ∧
  ((words Z k).card:ℝ) ≤ (2:ℝ)^(n*R) ∧
  ∀ (V : Jacobi.View n), (∀ w, w-rem G Z V L w ∈ words Z k) ∧
    ∀ (ν : Measure (Vec n)) [IsProbabilityMeasure ν], Isotropic ν C →
      ∀ a, Oracle V.x a T →
      let d := fun w => lossAt V.x V.U (rem G Z V L w)
      Integrable d ν ∧ (∫ w, d w ∂ν) ≤ water V.x a+8*δ

omit [NeZero n] in
theorem double {r : ℝ} (hr : 0 < r) (hd : 0 < δ) (hu : δ ≤ 1/8) (hc : 3 ≤ C) :
    let L := clockRate r (8*δ)
    let e := eps L δ
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      ∃ G : Jacobi.Covers δ (Sections.mass (8*δ) n) n,
        (depth L δ e n:ℝ)*Real.log n ≤ n*(L+2*δ) ∧
        (columns n (atoms e n)).real
          {Z | ¬Succeeds G Z L (scale*r) (r+price r+8*δ) C} ≤ Real.exp (-(n:ℝ)/8) := by
  intro L e
  have hl : 0 < L := mul_pos scale_pos (gross_pos hr (by positivity))
  obtain ⟨he,ht,hq,hs⟩ := tune hl hd hu
  have hl' : scale*r+optimum (scale*r) ≤ L := by
    unfold L;rw [clock];linarith [mul_pos scale_pos hd]
  have hi : (1+e)*(L+2*δ) ≤ (r+price r+8*δ)*Real.log 2*(2*(1-8*e)) := by
    rw [show (r+price r+8*δ)*Real.log 2 = (L+7*scale*δ)/2 by
      unfold L clockRate gross scale;ring]
    exact hs
  filter_upwards [room he ht hd,large (Real.exp (L+2*δ)),large (Schedule.high L δ),
    large (1/e),large (5*C/δ),rich he ht (show 6/e ≤ 40/e by gcongr;norm_num)]
    with n h hn hw hp hy hz
  intro nz
  have hm : 0 < (n:ℝ) := by linarith [h.dim]
  have hp' : 1/(2*(n:ℝ)) ≤ e := by
    rw [div_le_iff₀ he] at hp
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hy' : 5*C/n ≤ δ := by rw [div_le_iff₀ hd] at hy;rw [div_le_iff₀ hm];linarith
  obtain ⟨G⟩ := Jacobi.cover (n:=n) hd hu le_rfl
  refine ⟨G,(charges h hl hd).2,le_trans (measureReal_mono ?_) hz⟩
  intro Z hZ hgood
  apply hZ
  exact ⟨rate h hl hd hi,cardinal Z (rate h hl hd hi),fun V => ⟨in_book _ _ _,
    fun ν _ hν _ hx => accuracy G Z V h hl hd hu hq hl' ((Real.le_log_iff_exp_le hm).mpr hn)
      hw hp' hc hy' hgood hν hx⟩⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Reserve

/-! ## Inflate -/

open MeasureTheory Real Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Intrinsic
open Schedule Stage.Pivot

variable {n : ℕ} {x : Vec n} {a d u T α : ℝ}

theorem atomZero (ha : 0 < a) (_hu : 0 ≤ u) :
    min u a ≤ u + a*(0-atomRate a u) := by
  rw [atomRate]
  split
  next h => simp [h]
  next h =>
    rw [min_eq_right (le_of_not_ge h)]
    have hh := Real.log_le_sub_one_of_pos (div_pos (ha.trans (lt_of_not_ge h)) ha)
    have hm := mul_le_mul_of_nonneg_left hh ha.le
    rw [mul_sub,mul_div_cancel₀ _ ha.ne'] at hm
    linarith

theorem tangent (ha : 0 < a) (hu : 0 ≤ u) (hb : 0 < α) :
    min u a ≤ min u α + a*(atomRate α u-atomRate a u) := by
  rcases (rate_nonneg hb u).eq_or_lt with hh|hh
  · rw [(water_atom hb hu ha).2,←hh,neg_zero,Real.exp_zero,mul_one]
    exact atomZero ha hu
  rw [(water_atom hb hu ha).2]
  exact (water_atom ha hu hh).1

theorem upper_level (h : Oracle x a T) : a ≤ 1/T := by
  rw [le_div_iff₀ h.budget,←h.rate,←mul_div_assoc,div_le_iff₀ h.dim,one_mul,←h.trace]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    have hh := atomZero h.pos (h.nonneg i)
    linarith [le_min (h.nonneg i) h.pos.le]

theorem slope {S : ℝ} (h : Oracle x a T) (g : Oracle x α S) (hs : S ≤ T) :
    water x α ≤ water x a + (T-S)/S := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => tangent g.pos (h.nonneg i) h.pos
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib] at hh
  have hm : water x α ≤ water x a + α*(T-S) := by
    rw [water,water,←h.rate,←g.rate,←sub_div,←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right hh h.dim.le
  exact hm.trans (add_le_add_right ((mul_le_mul_of_nonneg_right (upper_level g)
    (sub_nonneg.mpr hs)).trans_eq (by ring)) _)

def factor (a d u : ℝ) := max 1 (u/max a d)
def extra (a d u : ℝ) := factor a d u-1+d
def variance (a d u : ℝ) := (u+d)/(1+extra a d u)

theorem factor_pos (a d u : ℝ) : 1 ≤ factor a d u := le_max_left _ _

theorem extra_pos (hd : 0 < d) : 0 < extra a d u := by
  unfold extra;linarith [factor_pos a d u]

theorem extra_le (hd : 0 < d) (hu : 0 ≤ u) :
    extra a d u ≤ u/d+d := by
  have hh : factor a d u ≤ 1+u/d := by
    refine max_le (le_add_of_nonneg_right (by positivity)) ?_
    exact (div_le_div_of_nonneg_left hu hd (le_max_right _ _)).trans (by linarith)
  unfold extra;linarith

theorem point (ha : 0 < a) (hd : 0 < d) (hu : 0 ≤ u) :
    Real.log (1+extra a d u) ≤ atomRate a u + d ∧
    variance a d u ≤ min u a + 2*d := by
  let f := factor a d u
  have hf : 1 ≤ f := factor_pos _ _ _
  have hp : 0 < f := by linarith
  have he : 1+extra a d u = f+d := by unfold extra f;ring
  constructor
  · have hh : Real.log f ≤ atomRate a u := by
      have hv := div_le_div_of_nonneg_left hu ha (le_max_left a d)
      unfold atomRate
      split
      next h =>
        have hf' : f ≤ 1 := max_le le_rfl (hv.trans ((div_le_one ha).mpr h))
        exact Real.log_nonpos hp.le hf'
      next h => exact Real.log_le_log hp (max_le ((one_le_div ha).mpr (le_of_not_ge h)) hv)
    rw [he]
    refine le_trans ?_ (add_le_add_left hh _)
    rw [←sub_le_iff_le_add',←Real.log_div (by positivity) hp.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hp];nlinarith
  rw [variance,he,div_le_iff₀ (by positivity)]
  have hh : u ≤ f*max a d := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  rcases le_total u a with h|h
  · rw [min_eq_left h];nlinarith
  rw [min_eq_right h]
  nlinarith [mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith) : max a d ≤ a+d) hp.le]

structure Adjustment (x : Vec n) (a d T : ℝ) where
  A : Data n
  t : ℝ
  pos : 0 < t
  upper : t ≤ 1/d+d
  trace : ∑ i, A.x i = n
  registers : ∀ i, t*A.x i = extra a d (x i)
  expenditure : Schedule.f A t ≤ T+d

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Intrinsic

/-! ## Diagonal -/

open MeasureTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Intrinsic
open Schedule Stage.Pivot
variable {n : ℕ} {x : Vec n} {a d T : ℝ}

theorem adjust (h : Oracle x a T) (hd : 0 < d) : Nonempty (Adjustment x a d T) := by
  have hn := h.dim
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.cast_pos.mp hn)
  let v := fun i => extra a d (x i)
  let t := (∑ i, v i)/n
  have pt : 0 < t := div_pos (Finset.sum_pos (fun _ _ => extra_pos hd)
    Finset.univ_nonempty) hn
  have ht : t ≤ 1/d+d := by
    rw [show t=(∑ i, v i)/n from rfl,div_le_iff₀ hn]
    refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => extra_le (a:=a) hd (h.nonneg i)).trans ?_
    rw [Finset.sum_add_distrib,←Finset.sum_div,h.trace,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  let u := fun i => v i/t
  have hu : (∑ i, u i) = n := by
    unfold u;rw [←Finset.sum_div,div_eq_iff pt.ne']; unfold t;rw [mul_div_cancel₀ _ hn.ne']
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  let A : Data n := ⟨u,i,fun j => hi j (Finset.mem_univ _),by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.cast_pos.mp hn).ne',fun _ => div_pos (extra_pos hd) pt,by linarith⟩
  have hv (i) : t*A.x i = extra a d (x i) := mul_div_cancel₀ _ pt.ne'
  refine ⟨A,t,pt,ht,hu,hv,?_⟩
  rw [Schedule.f,div_le_iff₀ hn]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun j _ => (point h.pos hd (h.nonneg j)).1
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    (div_eq_iff hn.ne').mp h.rate] at hh
  simp_rw [hv]
  linarith

def unit (n : ℕ) : Rotation n := LinearIsometryEquiv.refl ℝ _

namespace Adjustment
variable (P : Adjustment x a d T)

def amp (i : Fin n) := √((x i+d)/P.A.x i)
def forward (w : Vec n) := fun i => P.amp i*w i
def reverse (w : Vec n) := toLp 2 (fun i => w i/P.amp i)
def values := fun i => variance a d (x i)

theorem correct (h : Oracle x a T) (hd : 0 < d) (w : Vec n) :
    Reserve.row P.A (unit n) P.t (P.forward w) = quad (values (x:=x) (d:=d) (a:=a)) w := by
  unfold Reserve.row quad
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := h.nonneg i
  have hp := P.A.pos i
  change P.A.x i/(1+P.t*P.A.x i)*(P.amp i*w i)^2 = variance a d (x i)*_
  rw [P.registers,mul_pow,amp,Real.sq_sqrt (by positivity),variance]
  have hm := extra_pos (a:=a) (u:=x i) hd
  field_simp

theorem terminal (h : Oracle x a T) (hd : 0 < d) (w v : Vec n) :
    loss x w (P.reverse v) ≤ Reserve.row P.A (unit n) 0 (P.forward w-v) := by
  unfold Reserve.row quad loss
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := h.nonneg i
  have hp := P.A.pos i
  have ha : 0 < P.amp i := by unfold amp;positivity
  change x i*(w i-v i/P.amp i)^2 ≤ P.A.x i/(1+0*P.A.x i)*(P.amp i*w i-v i)^2
  rw [zero_mul,add_zero,div_one]
  have hv : P.A.x i * (P.amp i)^2 = x i+d := by
    rw [amp,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hp.ne']
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le) (sq_nonneg _)).trans ?_
  rw [←hv,mul_assoc,←mul_pow,mul_sub,mul_div_cancel₀ _ ha.ne']

theorem mean (h : Oracle x a T) (hd : 0 < d) :
    Stage.avg (values (x:=x) (d:=d) (a:=a)) ≤ water x a + 2*d := by
  have hn := h.dim
  rw [Stage.avg,water,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => (point h.pos hd (h.nonneg i)).2).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem lower (h : Oracle x a T) (hd : 0 < d) (i) : 0 ≤ variance a d (x i) := by
  have := h.nonneg i
  have := extra_pos (a:=a) (u:=x i) hd
  unfold variance;positivity

end Adjustment
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Intrinsic

/-! ## OracleCode -/

open MeasureTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Intrinsic
open Schedule Stage.Pivot
variable {n : ℕ} {x : Vec n} {a d T L e : ℝ}

def risk (ν : Measure (Vec n)) (x : Vec n) (U : Rotation n)
    {C : Finset (Space n)} (h : C.Nonempty) := ∫ w, nearest x U h w/n ∂ν

namespace Adjustment
variable (P : Adjustment x a d T) (Z : Fin (Reserve.atoms e n) → Vec n)

include P in
theorem exists_book (h : Oracle x a T) (hd : 0 < d) (hu : d ≤ 1/8)
    (hl : T+d ≤ L) (hr : L+2*d ≤ Real.log n) (hnt : 1/d+d ≤ n)
    (hm : Reserve.Room e d n) (hz : Star₁ Z Finset.univ e (Real.log (Reserve.atoms e n))) :
    let k := Reserve.depth L d e n
    ∃ C : Finset (Space n), ∃ hC : C.Nonempty,
      C.card ≤ Reserve.width n (Reserve.atoms e n)^k ∧
      ∀ ν : Measure (Vec n), IsProbabilityMeasure ν → Isotropic ν 3 →
        risk ν x (unit n) hC ≤ water x a + 2*d + 15/n := by
  classical
  intro k
  let W := Reserve.words Z k
  let C := W.image P.reverse
  have zero : (0:Vec n) ∈ W := by
    unfold W Reserve.words
    refine Finset.mem_image.mpr ⟨fun _ => finProdFinEquiv
      ((0:Fin (Reserve.atoms e n)),(0:Fin (Reserve.slots n))),Finset.mem_univ _,?_⟩
    simp [Reserve.playback,Reserve.atom,Reserve.scalar]
  have zero' : (0:Space n) ∈ C := by
    exact Finset.mem_image.mpr ⟨0,zero,by ext;simp [reverse]⟩
  let hC : C.Nonempty := ⟨0,zero'⟩
  refine ⟨C,hC,Finset.card_image_le.trans (Reserve.words_bound Z),?_⟩
  intro ν iν hν
  let y := values (a:=a) (d:=d) (x:=x)
  let g := fun w => nearest x (unit n) hC w/n
  have hn := h.dim
  have hy : Stage.avg y ≤ water x a+2*d := mean h hd
  have hm' : Stage.avg y ≤ 2 := hy.trans (by
    linarith [h.bounds.2.trans (Real.exp_le_one_iff.mpr (by linarith [h.budget]))])
  have hx : Stage.avg x ≤ 2 := by rw [Stage.avg,h.trace,div_self hn.ne'];norm_num
  have g0 (w) : 0 ≤ g w := div_nonneg (Finset.le_inf' _ _ (fun u _ =>
    Finset.sum_nonneg (fun i _ => mul_nonneg (h.nonneg i) (sq_nonneg _)))) hn.le
  have hp : 0 < L := by linarith [h.budget]
  have hk : (k:ℝ) ≤ n := le_of_mul_le_mul_right
    ((Reserve.charges hm hp hd).2.trans (mul_le_mul_of_nonneg_left hr hn.le))
    (by linarith [hm.logn] : 0 < Real.log n)
  have hs := P.upper.trans hnt
  have hw := Reserve.reserve_budget hm P.A P.pos.le hs
    ((P.expenditure.trans hl).trans (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(n:ℝ))))
  have hg : Measurable g := (nearest_cont _ _ _).measurable.div_const _
  refine (Reserve.risk (unit n) hν le_rfl hn h.nonneg (lower h hd) hx hm' hg g0 ?_ ?_).2.trans ?_
  · intro w hc
    change lossAt y (unit n) w ≤ n at hc
    let q := Reserve.tape P.A (unit n) Z e (Real.log (Reserve.atoms e n)) k P.t (P.forward w)
    let v := Reserve.playback Z q
    have hv : P.reverse v ∈ C := Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ (Finset.mem_univ q))
    have hr' : Reserve.row P.A (unit n) P.t (P.forward w) = lossAt y (unit n) w*n := by
      rw [P.correct h hd,lossAt,div_mul_cancel₀ _ hn.ne'];rfl
    have hk' : (k:ℝ)/(n:ℝ)^4 ≤ 1 := (div_le_iff₀ (by positivity)).mpr
      (by rw [one_mul];exact hk.trans (le_self_pow₀ (by linarith [hm.dim]) (by decide : 4 ≠ 0)))
    have hh := Reserve.walk P.A (unit n) Z hm.toSize hm.dim (by rw [P.trace];linarith)
      hz k P.pos.le hs hw (P.forward w) (by
        rw [hr'];nlinarith [hm.dim,mul_le_mul_of_nonneg_right hc hn.le])
    have ht : nearest x (unit n) hC w ≤ loss x w (P.reverse v) :=
      Finset.inf'_le (fun z => loss x w (unit n z)) hv
    have hh' := ht.trans ((P.terminal h hd w v).trans hh)
    unfold g
    rw [div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne']
    change _ ≤ lossAt y (unit n) w*n + 1
    rw [hr'] at hh'
    linarith
  · intro w _
    have ht := Finset.inf'_le (fun z => loss x w (unit n z)) zero'
    exact div_le_div_of_nonneg_right (ht.trans_eq (by simp [loss,quad,Block.frame,unit])) hn.le
  change (Stage.avg y+_) ≤ _
  linarith

end Adjustment

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Intrinsic

/-! ## Admissible -/

open MeasureTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Intrinsic
open Schedule Stage.Pivot
variable {n : ℕ} {x : Vec n} {a r ε : ℝ}

theorem uniform (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Vec n) a, Oracle x a (scale*r) →
      ∃ C : Finset (Space n), ∃ hC : C.Nonempty,
        (C.card:ℝ) ≤ (2:ℝ)^(n*r) ∧
        ∀ ν : Measure (Vec n), IsProbabilityMeasure ν → Isotropic ν 3 →
          risk ν x (unit n) hC ≤ water x a + ε := by
  let T := scale*r
  have hp : 0 < T := mul_pos scale_pos hr
  obtain ⟨d,hd,h₁⟩ := exists_between (show 0 < min (1/8:ℝ)
    (min (T/32) (min (ε*T/64) (ε/8))) by positivity)
  simp only [lt_min_iff] at h₁
  obtain ⟨hd',h₂,h₃,h₄⟩ := h₁
  let L := T-15*d
  let S := T-16*d
  have hS : 0 < S := by unfold S;linarith
  have hL : 0 < L := by unfold L;linarith
  let e := Reserve.eps L d
  obtain ⟨he',hu,_,ht⟩ := Reserve.tune hL hd hd'.le
  have hv : (1+e)*(L+2*d) ≤ r*Real.log 2*(2*(1-8*e)) := by
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    have hl : scale ≤ 2 := by unfold scale;linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [show r*Real.log 2=T/2 by unfold T scale;ring]
    unfold L;nlinarith
  have hg : (T-S)/S ≤ ε/2 := by
    rw [div_le_iff₀ hS]
    unfold S
    nlinarith
  filter_upwards [Reserve.rich he' hu (show 6/e ≤ 40/e by gcongr;norm_num),
    Reserve.room he' hu hd,large (Real.exp (L+2*d)),large (1/d+d),large (60/ε)]
    with n hz hm hn hnt hε
  intro x a ha
  obtain ⟨α,hα⟩ := (water_level x ha.nonneg ha.trace ha.dim hS).exists
  obtain ⟨P⟩ := adjust hα hd
  have hsp : ∃ Z : Fin (Reserve.atoms e n) → Vec n, Star₁ Z Finset.univ e
      (Real.log (Reserve.atoms e n)) := by
    by_contra! h
    have hh : {Z | ¬Star₁ Z Finset.univ e (Real.log (Reserve.atoms e n))} =
        (Set.univ : Set (Fin (Reserve.atoms e n) → Vec n)) := Set.eq_univ_of_forall h
    change (columns n (Reserve.atoms e n)).real {Z | ¬Star₁ Z Finset.univ e (Real.log (Reserve.atoms e n))} ≤ _ at hz
    rw [hh,probReal_univ] at hz
    have hi := Real.one_le_exp_iff.mp hz
    linarith [ha.dim]
  obtain ⟨Z,hZ⟩ := hsp
  obtain ⟨C,hC,hcard,hcost⟩ := P.exists_book Z hα hd hd'.le
    (by unfold S L;linarith) ((Real.le_log_iff_exp_le ha.dim).mpr hn) hnt hm hZ
  refine ⟨C,hC,?_,fun ν hν hν' => (hcost ν hν hν').trans ?_⟩
  · let W := Reserve.width n (Reserve.atoms e n)
    let k := Reserve.depth L d e n
    have ha' := Encode.Stream.fits_nat W W le_rfl
    have hh : C.card ≤ 2^(k*Stage.Pivot.width W) := by
      rw [mul_comm,pow_mul]
      exact hcard.trans (Nat.pow_le_pow_left ha'.le k)
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (Reserve.rate hm hL hd hv))
    rw [←Nat.cast_mul,Real.rpow_natCast]
    exact_mod_cast hh
  have ht' : 15/(n:ℝ) ≤ ε/4 := by
    rw [div_le_iff₀ he] at hε
    rw [div_le_iff₀ ha.dim]
    linarith
  linarith [slope ha hα (by change S ≤ T;unfold S;linarith)]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Intrinsic

/-! ## Dual -/

open scoped NNReal
open MeasureTheory ProbabilityTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Intrinsic
open Schedule Stage.Pivot
variable {n : ℕ} {x : Vec n} {a r ε : ℝ} {C : Finset (Space n)}
    {ν : Measure (Vec n)} [IsProbabilityMeasure ν]

theorem min_nonneg (hx : ∀ i, 0 ≤ x i) (U : Rotation n) (h : C.Nonempty) (w : Vec n) :
    0 ≤ nearest x U h w :=
  Finset.le_inf' _ _ fun _ _ => Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (sq_nonneg _)

theorem dual (h : C.Nonempty) (U : Rotation n) {b : Vec n → ℝ} {R s : ℝ}
    (hb : Integrable b ν) (hi : Integrable (nearest x U h) ν)
    (hc : (C.card:ℝ) ≤ Real.exp R)
    (hm : ∀ v : Space n, (∫ w, Real.exp (b w-s*loss x w v) ∂ν) ∈ Set.Ioc (0:ℝ) 1) :
    (∫ w, b w ∂ν)-R ≤ s*(∫ w, nearest x U h w ∂ν) := by
  let f := fun (v : Space n) w => Real.exp (b w-s*loss x w (U v))
  have hf (v : Space n) : Integrable (f v) ν :=
    Integrable.of_integral_ne_zero (hm (U v)).1.ne'
  have hp (w : Vec n) :
      Real.exp R*((b w-R)-s*nearest x U h w+1) ≤ ∑ v ∈ C, f v w := by
    obtain ⟨v,hv,he⟩ := Finset.exists_mem_eq_inf' h (fun v => loss x w (U v))
    refine le_trans ?_ (Finset.single_le_sum (f:=fun v => f v w)
      (fun _ _ => (Real.exp_pos _).le) hv)
    rw [nearest,he]
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    unfold f;congr 1;ring
  have ht := integral_mono (((hb.sub (integrable_const R)).sub (hi.const_mul s)).add
    (integrable_const 1) |>.const_mul (Real.exp R))
    (integrable_finsetSum C (fun v _ => hf v)) hp
  simp only [Pi.add_apply, Pi.sub_apply] at ht
  erw [integral_const_mul,integral_add ((hb.sub (integrable_const R)).sub (hi.const_mul s))
      (integrable_const 1),integral_sub (hb.sub (integrable_const R)) (hi.const_mul s),
    integral_sub hb (integrable_const R),integral_const_mul,integral_const,integral_const,
    probReal_univ,one_smul,one_smul,integral_finsetSum C (fun v _ => hf v)] at ht
  have hw : (∑ v ∈ C, ∫ w, f v w ∂ν) ≤ C.card := by
    simpa using Finset.sum_le_sum (s:=C) fun v _ =>
      (show (∫ w, f v w ∂ν) ≤ 1 from (hm (U v)).2)
  have hv := ht.trans (hw.trans hc)
  rw [mul_add,mul_one,add_le_iff_nonpos_left] at hv
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hv (Real.exp_pos _))

def tilt (a u z : ℝ) := (atomRate a u + min u a/a*z^2)/2

theorem normalizer {t q : ℝ} (ht : 0 ≤ t) (hq : q ≤ t) (hq' : q ≤ 1) (v : ℝ) :
    (∫ z, Real.exp ((Real.log (1+t-q)+q*z^2-t*(z-v)^2)/2) ∂gaussianReal 0 1)
      ∈ Set.Ioc (0:ℝ) 1 := by
  let y := 1+t-q
  have hy : 0 < y := by unfold y;linarith
  let c := t*v^2*(q-1)/(2*y)
  have hc : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity)
  let d : ℝ≥0 := NNReal.mk (1/y) (by positivity)
  have hd : d ≠ 0 := ne_of_gt (show (0:ℝ) < 1/y by positivity)
  have hh (z : ℝ) :
      gaussianPDFReal 0 1 z * Real.exp ((Real.log y+q*z^2-t*(z-v)^2)/2) =
        Real.exp c * gaussianPDFReal (t*v/y) d z := by
    have hs : Real.exp (Real.log y/2) = √y := by
      symm
      rw [Real.sqrt_eq_iff_eq_sq hy.le (by positivity),sq,← Real.exp_add,add_halves,Real.exp_log hy]
    have hw : -(z^2)/2 + (Real.log y+q*z^2-t*(z-v)^2)/2 =
        Real.log y/2+c+(-(z-t*v/y)^2/(2*(1/y))) := by
      unfold c;field_simp;unfold y;ring
    simp only [gaussianPDFReal,d,NNReal.coe_one,NNReal.coe_mk,mul_one,sub_zero]
    rw [mul_assoc,←Real.exp_add,hw,Real.exp_add,Real.exp_add,hs,mul_one_div,mul_one_div,
      Real.sqrt_div (by positivity)]
    field_simp
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  change (∫ z : ℝ, gaussianPDFReal 0 1 z*Real.exp ((Real.log y+q*z^2-t*(z-v)^2)/2)) ∈ _
  simp_rw [hh]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ hd,mul_one]
  exact ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr hc⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Intrinsic

/-! ## GaussianDual -/

open MeasureTheory ProbabilityTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Intrinsic
open Schedule Stage.Pivot
variable {n : ℕ} {x : Vec n} {a r u : ℝ} {C : Finset (Space n)}

theorem normalized (ha : 0 < a) (hu : 0 ≤ u) (v : ℝ) :
    (∫ z, Real.exp (tilt a u z-1/(2*a)*(u*(z-v)^2)) ∂gaussianReal 0 1) ∈ Set.Ioc (0:ℝ) 1 := by
  have hv : atomRate a u = Real.log (1+u/a-min u a/a) := by
    unfold atomRate
    split
    next h => rw [min_eq_left h,add_sub_cancel_right,Real.log_one]
    next h => rw [min_eq_right (le_of_not_ge h),div_self ha.ne',add_sub_cancel_left]
  have hx (z : ℝ) : tilt a u z-1/(2*a)*(u*(z-v)^2) =
      (Real.log (1+u/a-min u a/a)+min u a/a*z^2-u/a*(z-v)^2)/2 := by
    rw [tilt,hv];ring
  simp_rw [hx]
  exact normalizer (by positivity)
    (div_le_div_of_nonneg_right (min_le_left _ _) ha.le) ((div_le_one ha).mpr (min_le_right _ _)) _

theorem exact_lower (hx : Oracle x a (scale*r)) (h : C.Nonempty)
    (hc : (C.card:ℝ) ≤ (2:ℝ)^(n*r)) (U : Rotation n) :
    water x a ≤ risk (law n) x U h := by
  let b := fun w : Vec n => ∑ i, tilt a (x i) (w i)
  have hi (i : Fin n) : Integrable (fun w : Vec n => tilt a (x i) (w i)) (law n) :=
    ((integrable_const _).add
      ((Integrable.of_integral_ne_zero ((second i).trans_ne one_ne_zero)).const_mul _)).div_const _
  have hb : Integrable b (law n) := integrable_finsetSum _ fun i _ => hi i
  have hv (v : Space n) :
      (∫ w, Real.exp (b w-1/(2*a)*loss x w v) ∂law n) ∈ Set.Ioc (0:ℝ) 1 := by
    unfold b loss
    simp_rw [Finset.mul_sum,←Finset.sum_sub_distrib,Real.exp_sum]
    rw [law,integral_fintype_prod_eq_prod (fun i z =>
      Real.exp (tilt a (x i) z-1/(2*a)*(x i*(z-v i)^2)))]
    exact ⟨Finset.prod_pos fun i _ => (normalized hx.pos (hx.nonneg i) (v i)).1,
      Finset.prod_le_one₀ (fun i _ => (normalized hx.pos (hx.nonneg i) (v i)).1.le)
        (fun i _ => (normalized hx.pos (hx.nonneg i) (v i)).2)⟩
  have hm : ∫ w, b w ∂law n = Real.log 2*(n*r)+(∑ i, min (x i) a)/(2*a) := by
    unfold b
    rw [integral_finsetSum _ (fun i _ => hi i)]
    have he (i : Fin n) : (∫ w : Vec n, tilt a (x i) (w i) ∂law n) =
        (atomRate a (x i)+min (x i) a/a)/2 := by
      have hh := Integrable.of_integral_ne_zero ((second i).trans_ne one_ne_zero)
      unfold tilt
      rw [integral_div,integral_add (integrable_const _) (hh.const_mul _),integral_const,
        probReal_univ,one_smul,integral_const_mul,second,mul_one]
    simp_rw [he]
    rw [←Finset.sum_div,Finset.sum_add_distrib,←Finset.sum_div,
      (div_eq_iff hx.dim.ne').mp hx.rate,scale]
    ring
  rw [Real.rpow_def_of_pos (by norm_num)] at hc
  have hg := dual h U hb (nearest_integrable x hx.nonneg U h) hc hv
  rw [hm,add_sub_cancel_left,one_div,inv_mul_eq_div,div_le_div_iff_of_pos_right
    (mul_pos (by norm_num : (0:ℝ)<2) hx.pos)] at hg
  rw [risk,integral_div,water]
  exact div_le_div_of_nonneg_right hg hx.dim.le

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Intrinsic

/-! ## Radial -/

open MeasureTheory ProbabilityTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sphere
open Stage.Pivot
variable {n : ℕ}

def project (w : Vec n) := (√(n:ℝ)/√(radiusSq w)) • w
def uniform (n : ℕ) := (law n).map project

theorem project_measurable : Measurable (project (n:=n)) := by
  unfold project radiusSq;fun_prop

instance (n : ℕ) : IsProbabilityMeasure (uniform n) :=
  (Measure.isProbabilityMeasure_map_iff project_measurable.aemeasurable).mpr inferInstance

theorem nonneg (w : Vec n) : 0 ≤ radiusSq w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem ae_pos (hn : 0 < (n:ℝ)) : ∀ᵐ w ∂law n, 0 < radiusSq w := by
  let i : Fin n := ⟨0,Nat.cast_pos.mp hn⟩
  have hz : ∀ᵐ z ∂gaussianReal 0 1, z ≠ 0 := by
    rw [ae_iff];simp
    exact gaussianReal_absolutelyContinuous _ one_ne_zero (measure_singleton _)
  have he : MeasurePreserving (fun w : Vec n => w i) (law n) (gaussianReal 0 1) :=
    measurePreserving_eval (μ:=fun _ : Fin n => gaussianReal 0 1) i
  filter_upwards [he.quasiMeasurePreserving.ae hz] with w hw
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hw) (Finset.single_le_sum
    (f:=fun j => (w j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

theorem project_radius (hn : 0 < (n:ℝ)) :
    ∀ᵐ w ∂uniform n, radiusSq w = n := by
  rw [uniform,ae_map_iff project_measurable.aemeasurable (by
    change MeasurableSet {w : Vec n | radiusSq w = _}
    unfold radiusSq;exact measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [ae_pos hn] with w hw
  unfold radiusSq at hw
  simp only [radiusSq,project,Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum,
    div_pow,Real.sq_sqrt hn.le,Real.sq_sqrt hw.le]
  exact div_mul_cancel₀ _ hw.ne'

theorem commutes (U : Rotation n) (w : Vec n) :
    Block.frame U (project w) = project (Block.frame U w) := by
  rw [project,project,Encode.frame_norm]
  ext i;simp [Block.frame]

def Invariant (ν : Measure (Vec n)) := ∀ U : Rotation n, MeasurePreserving (Block.frame U) ν ν

theorem invariant (n : ℕ) : Invariant (uniform n) := by
  intro U
  have hm := Block.frame_law U
  refine ⟨hm.measurable,?_⟩
  rw [uniform,Measure.map_map hm.measurable project_measurable,
    show Block.frame U ∘ project = project ∘ Block.frame U from funext (commutes U),
    ←Measure.map_map project_measurable hm.measurable,hm.map_eq]

variable {ν : Measure (Vec n)}
theorem Invariant.power (h : Invariant ν) (U : Rotation n) (i : Fin n) (k : ℕ) :
    (∫ w, (Block.frame U w i)^k ∂ν) = ∫ w, (w i)^k ∂ν := by
  conv => rhs; rw [←(h U).map_eq,integral_map (h U).measurable.aemeasurable
    (((measurable_pi_apply i).pow_const k).aestronglyMeasurable)]

theorem Invariant.swap (h : Invariant ν) (i j : Fin n) (k : ℕ) :
    (∫ w, (w j)^k ∂ν) = ∫ w, (w i)^k ∂ν := by
  have hh := h.power (Jacobi.rearrange (Equiv.swap i j)) i k
  change (∫ w, (w (Equiv.swap i j i))^k ∂ν) = _ at hh
  rwa [Equiv.swap_apply_left] at hh

theorem Invariant.mean (h : Invariant ν) (i : Fin n)
    (hi : ∀ j, Integrable (fun w => (w j)^2) ν) :
    (∫ w, radiusSq w ∂ν) = n*(∫ w, (w i)^2 ∂ν) := by
  rw [show (fun w : Vec n => radiusSq w) = fun w => ∑ j, (w j)^2 by rfl,
    integral_finsetSum _ (fun j _ => hi j)]
  simp [fun j => h.swap i j 2]

theorem Invariant.pair (h : Invariant ν) (i j : Fin n) (hne : i ≠ j)
    (hi : ∀ j, Integrable (fun w => (w j)^4) ν) :
    (∫ w, (w i)^2*(w j)^2 ∂ν) = (∫ w, (w i)^4 ∂ν)/3 := by
  let G : Jacobi.Turn n := ⟨i,j,hne,√(1/2),√(1/2),by
    rw [Real.sq_sqrt (by norm_num)];norm_num⟩
  have hm := h G.rotate
  have hp (k) : Integrable (fun w => (Block.frame G.rotate w k)^4) ν :=
    hm.integrable_comp_of_integrable (hi k)
  have he (w : Vec n) :
      (w i)^2*(w j)^2 = ((2*((Block.frame G.rotate w i)^4+(Block.frame G.rotate w j)^4)) -
        ((w i)^4+(w j)^4))/6 := by
    change (w G.i)^2*(w G.j)^2 =
      (2*((G.apply w G.i)^4+(G.apply w G.j)^4)-((w G.i)^4+(w G.j)^4))/6
    rw [G.at_i,G.at_j]
    have hz : (√((1:ℝ)/2))^4 = 1/4 := by
      rw [show 4=2*2 from rfl,pow_mul,Real.sq_sqrt (by norm_num)];norm_num
    dsimp [G]
    ring_nf
    rw [hz]
    ring
  simp_rw [he]
  erw [integral_div,integral_sub (((hp i).add (hp j)).const_mul _) ((hi i).add (hi j)),
    integral_const_mul,integral_add (hp i) (hp j),integral_add (hi i) (hi j),
    h.power,h.power,h.swap i j]
  ring

theorem Invariant.four (h : Invariant ν) (i : Fin n)
    (hi : ∀ j, Integrable (fun w => (w j)^4) ν) :
    Integrable (fun w => radiusSq w^2) ν ∧
      (∫ w, radiusSq w^2 ∂ν) = n*(n+2)*(∫ w, (w i)^4 ∂ν)/3 := by
  let f := fun (j k : Fin n) (w : Vec n) => (w j)^2*(w k)^2
  let z := ∫ w, (w i)^4 ∂ν
  have hf (j k) : Integrable (f j k) ν := by
    refine ((hi j).add (hi k)).mono' (by unfold f;fun_prop) (Filter.Eventually.of_forall fun w => ?_)
    simp only [f,Pi.add_apply,Real.norm_of_nonneg (show 0 ≤ (w j)^2*(w k)^2 by positivity)]
    nlinarith [sq_nonneg ((w j)^2-(w k)^2)]
  have hv (j k) : (∫ w, f j k w ∂ν) = z/3 + if j=k then 2*z/3 else 0 := by
    split
    next he =>
      subst k
      simp only [f,←pow_add]
      rw [h.swap i j]
      unfold z;norm_num;ring
    next he => rw [add_zero];exact (h.pair j k he hi).trans (congrArg (·/3) (h.swap i j 4))
  have he (w : Vec n) : radiusSq w^2 = ∑ j, ∑ k, f j k w := by
    simp only [radiusSq,sq (∑ i, w i^2),Finset.sum_mul,Finset.mul_sum,f]
    exact Finset.sum_comm
  simp_rw [he]
  have hh j := integrable_finsetSum Finset.univ (fun k _ => hf j k)
  refine ⟨integrable_finsetSum _ (fun j _ => hh j),?_⟩
  rw [integral_finsetSum _ (fun j _ => hh j)]
  simp_rw [fun j => integral_finsetSum Finset.univ (fun k _ => hf j k),hv]
  simp [Finset.sum_add_distrib,z];ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sphere

/-! ## Isotropy -/

open MeasureTheory ProbabilityTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sphere
open Stage.Pivot
variable {n : ℕ}

theorem norm_bound (w : Vec n) (i : Fin n) : (w i)^2 ≤ radiusSq w :=
  Finset.single_le_sum (f:=fun j => (w j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem isotropic (hn : 0 < (n:ℝ)) : Isotropic (uniform n) 3 := by
  have hh := invariant n
  have hm (i : Fin n) : Integrable (fun w => (w i)^2) (uniform n) := by
    refine (integrable_const (n:ℝ)).mono' (by exact ((measurable_pi_apply i).pow_const _).aestronglyMeasurable) ?_
    filter_upwards [project_radius hn] with w hw
    rw [Real.norm_of_nonneg (sq_nonneg _),←hw]
    exact norm_bound w i
  have hq (i : Fin n) : Integrable (fun w => (w i)^4) (uniform n) := by
    refine (integrable_const ((n:ℝ)^2)).mono' (by exact ((measurable_pi_apply i).pow_const _).aestronglyMeasurable) ?_
    filter_upwards [project_radius hn] with w hw
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (w i)^4),←hw]
    nlinarith [norm_bound w i]
  refine ⟨fun U i => ?_,fun U i => (hh U).integrable_comp_of_integrable (hq i),fun U i => ?_⟩
  · have he := hh.mean i hm
    rw [integral_congr_ae (project_radius hn),integral_const,probReal_univ,one_smul] at he
    rw [hh.power]
    exact (mul_left_cancel₀ hn.ne' (he.symm.trans (mul_one _).symm))
  rw [hh.power]
  have he := (hh.four i hq).2
  rw [integral_congr_ae (show (fun w => radiusSq w^2) =ᵐ[uniform n] (fun _ => (n:ℝ)^2) by
    filter_upwards [project_radius hn] with w hw;rw [hw]),
    integral_const,probReal_univ,one_smul] at he
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)*(n+2) by positivity)
  linarith

def delta (w : Vec n) := w-project w
def displacement (n : ℕ) := (law n).map delta

theorem delta_meas : Measurable (delta (n:=n)) :=
  measurable_id.sub project_measurable

theorem displacement_law (n : ℕ) : Invariant (displacement n) := by
  intro U
  have hm := Block.frame_law U
  have he : Block.frame U ∘ delta = delta ∘ Block.frame U := by
    ext w i
    simp only [Function.comp_apply,delta,←commutes]
    simp [Block.frame]
  refine ⟨hm.measurable,?_⟩
  rw [displacement,Measure.map_map hm.measurable delta_meas,he,
    ←Measure.map_map delta_meas hm.measurable,hm.map_eq]

theorem inverse (w : Vec n) :
    radiusSq (delta w) = (√(radiusSq w)-√(n:ℝ))^2 ∨ radiusSq w = 0 := by
  rcases (nonneg w).eq_or_lt with h|h
  · exact Or.inr h.symm
  left
  have hs : delta w = (1-√(n:ℝ)/√(radiusSq w)) • w := by
    rw [delta,project,sub_smul,one_smul]
  rw [hs]
  simp only [radiusSq,Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum]
  change (1-√(n:ℝ)/√(radiusSq w))^2*radiusSq w = _
  conv => lhs; rhs; rw [←Real.sq_sqrt h.le]
  rw [←mul_pow,sub_mul,one_mul,div_mul_cancel₀ _ (Real.sqrt_pos.mpr h).ne'];rfl

theorem control (hn : 0 < (n:ℝ)) (w : Vec n) :
    radiusSq (delta w) ≤ (radiusSq w-n)^2/n := by
  have hw := nonneg w
  rw [le_div_iff₀ hn]
  rcases inverse w with h|h
  · rw [h]
    have hh := mul_le_mul_of_nonneg_left
      (show (n:ℝ) ≤ (√(radiusSq w)+√(n:ℝ))^2 by
        nlinarith [Real.sq_sqrt hn.le,Real.sqrt_nonneg (radiusSq w),Real.sqrt_nonneg (n:ℝ)])
      (sq_nonneg (√(radiusSq w)-√(n:ℝ)))
    rw [←mul_pow,mul_comm (_-_) (_+_),←sq_sub_sq,Real.sq_sqrt hw,Real.sq_sqrt hn.le] at hh
    exact hh
  simp [delta,project,h]

theorem moments (hn : 0 < (n:ℝ)) :
    Integrable (fun w => (radiusSq w-n)^2/n) (law n) ∧
      (∫ w, (radiusSq w-n)^2/n ∂law n) = 2 := by
  let i : Fin n := ⟨0,Nat.cast_pos.mp hn⟩
  have hh : Invariant (law n) := Block.frame_law
  have h₂ (j : Fin n) := Integrable.of_integral_ne_zero ((second j).trans_ne one_ne_zero)
  have h₄ (j : Fin n) := Integrable.of_integral_ne_zero ((fourth j).trans_ne (by norm_num))
  obtain ⟨hi,hv⟩ := hh.four i h₄
  rw [fourth] at hv
  have hm := hh.mean i h₂
  rw [second,mul_one] at hm
  have h : Integrable radiusSq (law n) := integrable_finsetSum _ fun j _ => h₂ j
  simp_rw [show ∀ w : Vec n, (radiusSq w-n)^2 = radiusSq w^2-2*n*radiusSq w+(n:ℝ)^2 by
    intro;ring]
  refine ⟨((hi.sub (h.const_mul _)).add (integrable_const _)).div_const _,?_⟩
  erw [integral_div,integral_add (hi.sub (h.const_mul _)) (integrable_const _),
    integral_sub hi (h.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul,
    hv,hm,div_eq_iff hn.ne']
  ring

theorem average (hn : 0 < (n:ℝ)) (i : Fin n) :
    Integrable (fun w => (delta w i)^2) (law n) ∧
      (∫ w, (delta w i)^2 ∂law n) ≤ 2/n := by
  have hm (j : Fin n) : Integrable (fun w => (delta w j)^2) (law n) := by
    refine (moments hn).1.mono' (by have := delta_meas (n:=n);fun_prop) ?_
    filter_upwards with w
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (norm_bound _ _).trans (control hn w)
  have ht : Integrable (fun w => radiusSq (delta w)) (law n) :=
    integrable_finsetSum _ fun j _ => hm j
  have hg : (∫ w, radiusSq (delta w) ∂law n) ≤ 2 :=
    (integral_mono ht (moments hn).1 (control hn)).trans_eq (moments hn).2
  have hq (j : Fin n) : Integrable (fun w => (w j)^2) (displacement n) :=
    (integrable_map_measure ((measurable_pi_apply j).pow_const 2).aestronglyMeasurable delta_meas.aemeasurable).mpr (hm j)
  have he := (displacement_law n).mean i hq
  unfold displacement at he
  rw [integral_map delta_meas.aemeasurable (by apply Measurable.aestronglyMeasurable;unfold radiusSq;fun_prop),
    integral_map delta_meas.aemeasurable ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable] at he
  exact ⟨hm i,(le_div_iff₀' hn).mpr (he.symm.trans_le hg)⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sphere

/-! ## Transfer -/

open MeasureTheory ProbabilityTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sphere
open Stage.Pivot Intrinsic
variable {n : ℕ} {x : Vec n} {C : Finset (Space n)} (U : Rotation n) (h : C.Nonempty)
    {a T e : ℝ}

theorem comparison (hx : ∀ i, 0 ≤ x i) (he : 0 < e) (w z : Vec n) :
    nearest x U h w ≤ (1+e)*nearest x U h z + (1+1/e)*quad x (w-z) := by
  obtain ⟨v,hv,hmin⟩ := Finset.exists_mem_eq_inf' h (fun v => loss x z (U v))
  refine (Finset.inf'_le (fun y => loss x w (U y)) hv).trans ?_
  rw [nearest,hmin,loss,loss,quad,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.sub_apply]
  have hh : (w i-U v i)^2 ≤ (1+e)*(z i-U v i)^2+(1+1/e)*(w i-z i)^2 := by
    field_simp
    nlinarith [sq_nonneg (e*(z i-U v i)-(w i-z i))]
  linarith [mul_le_mul_of_nonneg_left hh (hx i)]

theorem expected (hx : Oracle x a T) :
    Integrable (fun w => quad x (delta w)) (law n) ∧
      (∫ w, quad x (delta w) ∂law n) ≤ 2 := by
  have hh i := (average hx.dim i).1.const_mul (x i)
  unfold quad
  refine ⟨integrable_finsetSum _ (fun i _ => hh i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hh i)]
  simp_rw [integral_const_mul]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (average hx.dim i).2 (hx.nonneg i)).trans ?_
  rw [←Finset.sum_mul,hx.trace,mul_div_cancel₀ _ hx.dim.ne']

theorem transfer (hx : Oracle x a T) (he : 0 < e) :
    risk (uniform n) x U h ≤ (1+e)*risk (law n) x U h+(1+1/e)*2/n ∧
    risk (law n) x U h ≤ (1+e)*risk (uniform n) x U h+(1+1/e)*2/n := by
  have hn := hx.dim
  have hi := nearest_integrable x hx.nonneg U h
  have hm := (expected hx).1.const_mul (1+1/e)
  have hv (w : Vec n) : nearest x U h (project w) ≤
      (1+e)*nearest x U h w+(1+1/e)*quad x (delta w) := by
    have hh := comparison U h hx.nonneg he (project w) w
    have heq : quad x (project w-w) = quad x (delta w) := by
      simp only [delta,quad,Pi.sub_apply,sub_sq_comm (project w _) (w _)]
    rwa [heq] at hh
  have hk : Integrable (fun w => nearest x U h (project w)) (law n) := by
    refine ((hi.const_mul (1+e)).add hm).mono'
      (((nearest_cont x U h).measurable.comp project_measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (min_nonneg hx.nonneg U h _)]
    exact hv w
  have h₁ := integral_mono hk ((hi.const_mul (1+e)).add hm) hv
  have h₂ := integral_mono hi ((hk.const_mul (1+e)).add hm)
    (fun w => comparison U h hx.nonneg he w (project w))
  simp only [Pi.add_apply] at h₁ h₂
  rw [integral_add (hi.const_mul _) hm,integral_const_mul,integral_const_mul] at h₁
  rw [integral_add (hk.const_mul _) hm,integral_const_mul,integral_const_mul] at h₂
  unfold risk uniform
  rw [integral_div,integral_div,integral_map project_measurable.aemeasurable
    (nearest_cont x U h).aestronglyMeasurable]
  have hg := mul_le_mul_of_nonneg_left (expected hx).2 (show 0 ≤ 1+1/e by positivity)
  constructor <;> rw [←mul_div_assoc,←add_div,div_le_div_iff_of_pos_right hn] <;> linarith

theorem comparison_gaussian (hx : ∀ i, 0 ≤ x i) (hn : 0 < (n:ℝ)) (D : ℝ) :
    Achieves x U C D ↔ risk (law n) x U h ≤ D := by
  rw [risk,integral_div,div_le_iff₀ hn,mul_comm D]
  have hh := nearest_integrable x hx U h
  constructor
  · rintro ⟨g,hg,hv,he⟩
    refine le_trans (integral_mono hh hg ?_) he
    intro w
    obtain ⟨u,hu,hle⟩ := hv w
    exact (Finset.inf'_le (fun z => loss x w (U z)) hu).trans hle
  · intro hle
    refine ⟨_,hh,?_,hle⟩
    intro w
    obtain ⟨v,hv,hmin⟩ := Finset.exists_mem_eq_inf' h (fun v => loss x w (U v))
    exact ⟨v,hv,hmin.ge⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sphere

/-! ## Intrinsic -/

open MeasureTheory ProbabilityTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Intrinsic
open Stage.Pivot
variable {n : ℕ} {x : Vec n} {C : Finset (Space n)} {ν : Measure (Vec n)}
    {a r ε : ℝ}

def attainable (ν : Measure (Vec n)) (r : ℝ) (x : Vec n) :=
  {d : ℝ | ∃ C : Finset (Space n), ∃ h : C.Nonempty,
    (C.card:ℝ) ≤ (2:ℝ)^(n*r) ∧ risk ν x (unit n) h = d}
def oracle (ν : Measure (Vec n)) (r : ℝ) (x : Vec n) := sInf (attainable ν r x)

theorem nonempty (ν : Measure (Vec n)) (hr : 0 < r) (x : Vec n) :
    (attainable ν r x).Nonempty := by
  refine ⟨_,{0},Finset.singleton_nonempty _,?_,rfl⟩
  simpa using Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (by positivity : 0 ≤ n*r)

theorem bound (hx : ∀ i, 0 ≤ x i) (ν : Measure (Vec n)) (r : ℝ) :
    BddBelow (attainable ν r x) := by
  refine ⟨0,?_⟩
  rintro _ ⟨C,hC,_,rfl⟩
  exact integral_nonneg fun w => div_nonneg (min_nonneg hx _ _ _) (Nat.cast_nonneg _)

theorem oracle_upper (hx : ∀ i, 0 ≤ x i) (h : C.Nonempty)
    (hc : (C.card:ℝ) ≤ (2:ℝ)^(n*r)) :
    oracle ν r x ≤ risk ν x (unit n) h :=
  csInf_le (bound hx _ _) ⟨C,h,hc,rfl⟩

theorem uniform_sphere (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Vec n) a, Oracle x a (scale*r) →
      |oracle (Sphere.uniform n) r x-water x a| ≤ ε ∧
      |oracle (law n) r x-water x a| ≤ ε := by
  let t := ε/2
  have ht : 0 < t := half_pos he
  filter_upwards [uniform hr he, large ((1+1/t)*2/t)] with n hu hn
  intro x a h
  obtain ⟨C,hC,hc,hν⟩ := hu x a h
  have hm : (1+1/t)*2/n ≤ t := by
    rw [div_le_iff₀ ht] at hn
    rw [div_le_iff₀ h.dim];linarith
  have hh : water x a ≤ 1 := h.bounds.2.trans
    (Real.exp_le_one_iff.mpr (by linarith [h.budget]))
  refine ⟨abs_sub_le_iff.mpr ⟨?_,?_⟩,abs_sub_le_iff.mpr ⟨?_,?_⟩⟩
  · linarith [(oracle_upper h.nonneg hC hc).trans
      (hν _ inferInstance (Sphere.isotropic h.dim))]
  · rw [sub_le_comm]
    refine le_csInf (nonempty _ hr _) ?_
    rintro _ ⟨D,hD,hd,rfl⟩
    have hg := (exact_lower h hD hd (unit n)).trans (Sphere.transfer (unit n) hD h ht).2
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+t)
    have hy := mul_le_mul_of_nonneg_left hh ht.le
    unfold t at *;nlinarith
  · linarith [(oracle_upper h.nonneg hC hc).trans (hν _ inferInstance (gaussian_iso n))]
  rw [sub_le_comm]
  refine le_csInf (nonempty _ hr _) ?_
  rintro _ ⟨D,hD,hd,rfl⟩
  exact (sub_le_self _ he.le).trans (exact_lower h hD hd (unit n))

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Intrinsic

/-! ## Equivalence -/

open MeasureTheory ProbabilityTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sphere
open Stage.Pivot Intrinsic
variable {n : ℕ} {x : Vec n} {C : Finset (Space n)} {a r b ε : ℝ}

def reference (own : Bool) (r : ℝ) (x : Vec n) (a : ℝ) :=
  if own then oracle (uniform n) r x else water x a

def feasible (own : Bool) (r b : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ C : Finset (Space n), ∃ h : C.Nonempty,
    (C.card:ℝ) ≤ Real.exp (n*((r+b+ε)*Real.log 2)) ∧
    ∀ (x : Vec n) a, Oracle x a (scale*r) → ∀ U : Rotation n,
      risk (uniform n) x U h ≤ reference own r x a+ε

theorem margins (hr : 0 < r) (he : 0 < ε) (own : Bool) :
    let t := min (ε/8) (1/8)
    ∀ᶠ n : ℕ in atTop, ∀ (x : Vec n) a, Oracle x a (scale*r) →
      |reference own r x a-water x a| ≤ t ∧ (1+1/t)*2/n ≤ t := by
  intro t
  have ht : 0 < t := by unfold t;positivity
  filter_upwards [uniform_sphere hr ht,large ((1+1/t)*2/t)] with n hm hn
  intro x a h
  rw [div_le_iff₀ ht] at hn
  refine ⟨?_,(div_le_iff₀ h.dim).mpr (by linarith)⟩
  cases own
  · simpa [reference] using ht.le
  · exact (hm x a h).1

theorem common (hr : 0 < r) (own : Bool) :
    feasible own r (price r) := by
  intro ε he
  let t := min (ε/8) (1/8)
  have ht : 0 < t := by unfold t;positivity
  filter_upwards [zero_achievable hr ε he,margins hr he own,large 1] with n hz hm hn
  obtain ⟨C,hc,hg⟩ := hz
  have hC : C.Nonempty := by
    have h₀ (i : Fin n) : 0 ≤ (fun _ => (1:ℝ)) i := zero_le_one
    have h₁ : (∑ _ : Fin n,(1:ℝ)) = n := by simp
    obtain ⟨a,ha⟩ := (water_level _ h₀ h₁ (by linarith) (mul_pos scale_pos hr)).exists
    obtain ⟨_,_,hh,_⟩ := hg _ a h₀ h₁ ha.pos ha.rate (unit n)
    obtain ⟨v,hv,_⟩ := hh 0
    exact ⟨v,hv⟩
  refine ⟨C,hC,hc,?_⟩
  intro x a h U
  have hh := (comparison_gaussian U hC h.nonneg h.dim _).mp
    (hg _ _ h.nonneg h.trace h.pos h.rate U)
  obtain ⟨hl,hu⟩ := hm x a h
  have hw := h.bounds.2.trans (Real.exp_le_one_iff.mpr (by linarith [h.budget]))
  have hb : t ≤ ε/8 := min_le_left _ _
  refine (transfer U hC h ht).1.trans ?_
  have hm' : |reference own r x a-water x a| ≤ t := hl
  have hu' : (1+1/t)*2/n ≤ t := hu
  change _ ≤ water x a + 0 at hh
  nlinarith [(abs_le.mp hm').1,mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 1+t)]

theorem lower (hr : 0 < r) {own : Bool} (h : feasible own r b) :
    price r ≤ b := by
  apply additive_converse hr
  intro ε he
  let t := min (ε/8) (1/8)
  have ht : 0 < t := by unfold t;positivity
  have ht' : t ≤ ε/8 := min_le_left _ _
  have ht'' : t ≤ 1/8 := min_le_right _ _
  filter_upwards [h t ht,margins hr he own,large 1] with n hz hm hn
  obtain ⟨C,hC,hc,hg⟩ := hz
  refine ⟨C,hc.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le)
    (Nat.cast_nonneg _))),?_⟩
  intro x a hx htr ha hL U
  have hh : Oracle x a (scale*r) :=
    ⟨by linarith,ha,mul_pos scale_pos hr,hx,htr,hL⟩
  obtain ⟨hl,hu⟩ := hm x a hh
  have hw := hh.bounds.2.trans (Real.exp_le_one_iff.mpr (by linarith [hh.budget]))
  have hm' : |reference own r x a-water x a| ≤ t := hl
  have hu' : (1+1/t)*2/n ≤ t := hu
  refine (comparison_gaussian U hC hx hh.dim _).mpr ((transfer U hC hh ht).2.trans ?_)
  change _ ≤ water x a+ε
  have hx' := (hg _ _ hh U).trans (show reference own r x a+t ≤ water x a+2*t by
    linarith [(abs_le.mp hm').2])
  nlinarith [mul_le_mul_of_nonneg_left hx' (show 0 ≤ 1+t by positivity)]

theorem equivalence (hr : 0 < r) (own : Bool) :
    IsLeast {b | 0 ≤ b ∧ feasible own r b} (price r) ∧
      sInf {b | 0 ≤ b ∧ feasible own r b} = price r := by
  have hh : IsLeast {b | 0 ≤ b ∧ feasible own r b} (price r) :=
    ⟨⟨(operational hr).2.2.2.1.1,common hr own⟩,fun _ h => lower hr h.2⟩
  exact ⟨hh,hh.csInf_eq⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Sphere

/-! ## Execution -/

open MeasureTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine
open Stage.Pivot Encode Sections Schedule Jacobi
variable {n B t : ℕ} (P : Plan n)

/-- Exact cap applied to this residual and this section, before computing the expensive
quadratic tests. The first two branches produce no candidate checks. -/
def tested (s : Plan.State n) (Z : Row n B) :=
  if s.1 < P.length ∧ P.ref s.1 ≤ P.ideal s.1 s.2 then
    let v := fun j => decideAt {x | windowTest P.U (P.weights (s.1+1)) P.e P.b s.2 x}
      (data P.mesh Z j)
    Finset.univ.filter fun i => v i ∧ earlier i v < P.N
  else ∅

theorem tested_le (s : Plan.State n) (Z : Row n B) :
    (tested P s Z).card ≤ P.N := by
  unfold tested
  split
  · exact charge _ _
  simp

/-- Work units count scan pairs, scalar projections and square matrix operations.
The trace follows the same state transition as the transcript. -/
def trace : (t : ℕ) → Plan.State n → (Fin t → Row n B) →
    (Plan.State n × (Fin t → Plan.Token B)) × ℝ
  | 0,s,_ => ((s,Fin.elim0),0)
  | t+1,s,Z =>
    let v := P.emit s.1 s.2 (Z 0)
    let u := trace t ((P.machine B).step (s,Z 0)) (fun j => Z j.succ)
    ((u.1.1,Fin.cons v u.1.2),
      (n:ℝ)^2*((tested P s (Z 0)).card+1:ℝ)+n*(B:ℝ)+(B:ℝ)^2+u.2)

theorem trace_ok (s : Plan.State n) (Z : Fin t → Row n B) :
    (trace P t s Z).1 = P.run t s Z ∧
    (trace P t s Z).2 ≤ t*((n:ℝ)^2*((P.N:ℝ)+1)+n*(B:ℝ)+(B:ℝ)^2) := by
  induction t generalizing s with
  | zero => simp [trace,Plan.run]
  | succ t ih =>
    obtain ⟨hh,ht⟩ := ih ((P.machine B).step (s,Z 0)) (fun j => Z j.succ)
    constructor
    · simp only [trace,Plan.run,hh]
    · rw [trace,Nat.cast_succ,add_mul,one_mul,add_comm ((t:ℝ)*_)]
      refine add_le_add ?_ ht
      gcongr
      exact tested_le _ _ _

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine

/-! ## Loops -/

open MeasureTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine
open Stage.Pivot Encode Sections Schedule Jacobi
variable {n N M H : ℕ} {L e X δ V : ℝ} {mesh : Bool}
  (S : Scheme n N M H L e δ X mesh) (z : Dictionaries n M H L e) (W : View n)

def setup (A : Data n) (L e δ : ℝ) (k : ℕ) :=
  let d := tol e n
  let s := start A L δ d
  let T := Schedule.high L δ
  let it := Stage.Pivot.width (T/(d/2)) + Stage.Pivot.width (s/(1/(2*(n:ℝ)^2))) +
    k*Stage.Pivot.width (s/(Sections.step e n/(2*n)))
  (n:ℝ)^2*Jacobi.rounds n δ+n^4+n*(it:ℝ)

theorem setup_bound (h : Schedule.Large L e X n) (hr : Schedule.Room L e V δ n)
    (hu : δ ≤ 1/8) (I : Input n δ) (k : ℕ) (hk : (k:ℝ) ≤ n) :
    setup I.A L e δ k ≤ (n:ℝ)^2*Jacobi.rounds n δ+4*n^4 := by
  obtain ⟨h₁,h₂,h₃⟩ := resolution h hr
  obtain ⟨hs,hw,_⟩ := starts I.A h.Lpos I.pos h.tolerance.1 I.floor
  have hi := iterations h hr hu (hs.le.trans hw) le_rfl h₁
  have hj := iterations h hr hu hs.le hw h₂
  have hl := iterations h hr hu hs.le hw h₃
  have hh := Nat.add_le_add (Nat.add_le_add hi hj) (Nat.mul_le_mul
    (by exact_mod_cast hk : k ≤ n) hl)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at hc
  unfold setup;dsimp only;push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  have hp := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) n)
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (n:ℝ) by linarith [h.dim])
    (show 0 ≤ (n:ℝ)^3 by positivity)]

def issued (w : Vec n) : Message n M H L e :=
  let := S.nz
  let := S.early
  let := S.late
  S.P.message z S.F W w

def runBudget (w : Vec n) : ℝ :=
  let := S.nz
  let g := S.P.serve W
  let p := g.J.P
  let u := setup g.I.A L e δ p.length
  if p.atSource w ≤ S.P.cut S.F W then
    u + (∑ i, (trace p _ (p.startAt w) (z.1 i)).2) +
      H*((n:ℝ)^2+g.k*(n:ℝ)*last n+(g.k:ℝ)^3)
  else u

def readBudget (n t : ℕ) {B K : ℕ} (m : Option (Tape M t B K N H)) : ℝ :=
  match m with
  | none => n
  | some p => n*((t:ℝ)+p.rank)

theorem rejected (w : Vec n) (hc : let := S.nz
    S.P.cut S.F W < (S.P.serve W).J.P.atSource w) :
    issued S z W w = none ∧ runBudget S z W w =
      (let := S.nz
       let g := S.P.serve W
       setup g.I.A L e δ g.J.P.length) := by
  simp [issued,runBudget,Design.message,Chain.encode,Chain.test,not_le.mpr hc]

theorem recovered (w : Vec n) :
    (let := S.nz
     let := S.early
     let := S.late
     Design.recover mesh z (issued S z W w) = S.P.reproduction z S.F W w) := rfl

theorem reading (hn : 1 ≤ pool L e n) (w : Vec n) :
    readBudget n (pool L e n) (issued S z W w) ≤ decoding n L e := by
  unfold readBudget decoding
  split
  · exact le_mul_of_one_le_right (by positivity) (by
      exact_mod_cast hn.trans (Nat.le_add_right _ (Sections.count e n)))
  next p _ => gcongr;exact p.le

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine

/-! ## Accounting -/

open MeasureTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine
open Stage.Pivot Encode Sections Schedule Jacobi
variable {n N M H : ℕ} {L e X δ V : ℝ} {mesh : Bool}
  (S : Scheme n N M H L e δ X mesh) (z : Dictionaries n M H L e) (W : View n)

theorem schedule_tail (i : ℕ) (hi : let := S.nz; (S.P.serve W).J.P.length ≤ i) :
    let := S.nz
    (S.P.serve W).J.P.changes i = false := by
  have := S.nz
  let g := S.P.serve W
  obtain ⟨P,_,_,_,_,hs,hf,_⟩ := g.runs.knots
  have he : P.knots g.J.P.length = P.t := by rw [←hs,←g.runs.final,hf]
  have hx (j : ℕ) (hj : g.J.P.length ≤ j) : P.knots j = P.t := by
    induction j, hj using Nat.le_induction with
    | base => exact he
    | succ j _ ih =>
      rw [Partition.knots,ih,Partition.chop,sub_self,ite_eq_left P.step_pos.le]
  change g.J.P.changes i = false
  simp [Plan.changes,Plan.weights,hs,hx i hi,hx (i+1) (Nat.le.step hi)]

theorem execution (h : Schedule.Large L e X n) (hr : Schedule.Room L e V δ n)
    (hu : δ ≤ 1/8) (hs : SizedWork L e X n) (w : Vec n) :
    runBudget S z W w ≤ 4*encoding n N M H L e δ ∧
    readBudget n (pool L e n) (issued S z W w) ≤ (4*L+6)*(n:ℝ)^2/√(Real.log n) := by
  have := S.nz
  let g := S.P.serve W
  let p := g.J.P
  have hp : (p.length:ℝ) ≤ n := le_trans (by exact_mod_cast
    (g.runs.len.trans (Nat.le_add_right _ (pad L e n)))) hs.cap
  have h₁ := setup_bound h hr hu g.I p.length hp
  have h₂ : (∑ i, (trace p _ (p.startAt w) (z.1 i)).2) ≤
      M*(pool L e n:ℝ)*((n:ℝ)^2*((N:ℝ)+1)+n*(Sections.first n:ℝ)+(Sections.first n:ℝ)^2) := by
    refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => (trace_ok p (p.startAt w) (z.1 i)).2).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,
      show p.N=N from g.runs.scan]
  have h₃ : (H:ℝ)*((n:ℝ)^2+g.k*(n:ℝ)*last n+(g.k:ℝ)^3) ≤
      H*((n:ℝ)^2+Sections.count e n*(n:ℝ)*last n+(Sections.count e n:ℝ)^3) := by
    have hk := g.J.Q.le
    gcongr
  have hadd {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      a+4*b+c+d ≤ 4*(a+b+c+d) ∧ a+4*b ≤ 4*(a+b+c+d) := by constructor <;> linarith
  refine ⟨?_,(reading S z W (by unfold pool steps;omega) w).trans hs.estimates.2.2.1⟩
  unfold runBudget encoding
  dsimp only
  split
  · refine le_trans (add_le_add (add_le_add h₁ h₂) h₃) ?_
    exact (hadd (by positivity) (by positivity) (by positivity) (by positivity)).1
  · refine h₁.trans ?_
    exact (hadd (by positivity) (by positivity) (by positivity) (by positivity)).2

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine

/-! ## Meter -/

open MeasureTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine
open Stage.Pivot Encode Sections Schedule Jacobi
namespace ReserveCost
open Reserve
variable {n k B : ℕ} {e L δ X : ℝ}
  (A : Data n) (U : Rotation n) (Z : Fin B → Vec n) [NeZero B]

/-- A section performs one matrix-vector multiplication per alphabet symbol.
The second component counts the corresponding scalar products and accumulations
in units of one dense square matrix pass. -/
def record (e b : ℝ) : (k : ℕ) → ℝ → Vec n → (Fin k → Fin (Reserve.width n B)) × ℝ
  | 0,_,_ => (Fin.elim0,0)
  | k+1,s,w =>
    let t := Reserve.next A e b s
    let j := winner A U Z t w
    let u := record e b k t (w-atom Z j)
    (Fin.cons j u.1,(n:ℝ)^2*(Reserve.width n B:ℝ)+u.2)

theorem path (e b s : ℝ) (w : Vec n) :
    (record A U Z e b k s w).1 = tape A U Z e b k s w ∧
    (record A U Z e b k s w).2 = k*(n:ℝ)^2*Reserve.width n B := by
  induction k generalizing s w with
  | zero => simp [record,tape]
  | succ k ih =>
    simp only [record,tape,(ih _ _).1,(ih _ _).2,Nat.cast_succ]
    exact ⟨trivial,by ring⟩

variable [NeZero n] (G : Jacobi.Covers δ X n) (D : Fin (atoms e n) → Vec n) (W : View n)

def initCost (n : ℕ) (δ L : ℝ) :=
  (n:ℝ)^2*Jacobi.rounds n δ+n^4+n*(Stage.Pivot.width (Schedule.high L δ/(1/(2*(n:ℝ)))):ℝ)

def process (L : ℝ) (w : Vec n) :=
  let I := G.input (G.address W)
  let s := startAt G W L
  if row I.A I.U s w ≤ (n:ℝ)^2 then
    let u := record I.A I.U D e (Real.log (atoms e n)) (depth L δ e n) s w
    (u.1,initCost n δ L+u.2)
  else
    ((fun _ => finProdFinEquiv ((0:Fin (atoms e n)),(0:Fin (slots n)))),initCost n δ L)

theorem process_ok (L : ℝ) (w : Vec n) :
    w-playback D (process G D W L w).1 = rem G D W L w ∧
    (process G D W L w).2 ≤ initCost n δ L+(depth L δ e n:ℝ)*n^2*
      (Reserve.width n (atoms e n):ℝ) := by
  unfold process rem error
  dsimp only
  split
  · simp only [Reserve.residual,(path _ _ _ _ _ _ _).1,(path _ _ _ _ _ _ _).2]
    exact ⟨trivial,le_rfl⟩
  · simp [playback,atom,scalar]
    positivity

omit [NeZero n] in
theorem initial_cost (_hL : 0 < L) (hd : 0 < δ) (hu : δ ≤ 1/8) :
    ∀ᶠ n : ℕ in atTop, initCost n δ L ≤ 6*(n:ℝ)^8 := by
  filter_upwards [large 16,large (16/δ),large (Schedule.high L δ)] with n hn hδ hL'
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 1 ≤ (n:ℝ) := by linarith
  have hx : Sections.mass (8*δ) n ≤ (n:ℝ)^6 := by
    unfold Sections.mass
    have hh : 128*(n:ℝ)^3/(8*δ) ≤ (n:ℝ)^4 := by
      rw [div_le_iff₀ hd] at hδ
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hδ (by positivity : 0 ≤ (n:ℝ)^3)]
    refine (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (by positivity)).trans
      ((sub_le_self _ zero_le_one).trans hh)) (sq_nonneg _)).trans_eq ?_
    ring
  have hr := steps_bound hm hd hu hx (one_le_pow₀ hm)
  have ha : 0 < Schedule.high L δ := by unfold Schedule.high;positivity
  have hi : (Stage.Pivot.width (Schedule.high L δ/(1/(2*(n:ℝ)))):ℝ) ≤ (n:ℝ)^2 := by
    rw [←Nat.cast_pow,Nat.cast_le,Stage.Pivot.width,Nat.ceil_le,div_le_iff₀ (by linarith [logtwo]),
      Nat.cast_pow]
    have hh : Schedule.high L δ/(1/(2*(n:ℝ)))+1 ≤ (n:ℝ)^3 := by
      rw [one_div,div_inv_eq_mul];nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (n:ℝ))]
    have ht := Real.log_le_log (by positivity) hh
    rw [Real.log_pow] at ht
    push_cast at ht
    nlinarith [Real.log_le_sub_one_of_pos hp,mul_le_mul_of_nonneg_left logtwo (sq_nonneg (n:ℝ))]
  unfold initCost
  nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left hi hp.le,
    pow_le_pow_right₀ hm (by decide : 3 ≤ 8),pow_le_pow_right₀ hm (by decide : 4 ≤ 8)]

end ReserveCost

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine

/-! ## Counts -/

open MeasureTheory Real Filter WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine
open Stage.Pivot Encode Sections Schedule Jacobi
namespace ReserveCost
open Reserve
variable {L e δ X : ℝ}

theorem time (hL : 0 < L) (he : 0 < e) (hd : 0 < δ) (hu : δ ≤ 1/8) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (G : Jacobi.Covers δ X n)
      (D : Fin (atoms e n) → Vec n) (W : View n) (w : Vec n),
      (depth L δ e n:ℝ)*Real.log n ≤ n*(L+2*δ) →
      (process G D W L w).2 ≤ 6*(n:ℝ)^8+2*(n:ℝ)^14*(n:ℝ)^(40/e) ∧
      (n:ℝ)*depth L δ e n ≤ (n:ℝ)^2*(L+2*δ)/Real.log n := by
  filter_upwards [initial_cost hL hd hu,large 16,large (Real.exp (L+2*δ))] with n hi hn hl
  intro _ G D W w hk
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 1 ≤ (n:ℝ) := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hk' : (depth L δ e n:ℝ) ≤ n := le_of_mul_le_mul_right
    (hk.trans (mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le hp).mpr hl) hp.le)) hlog
  have hs : (slots n:ℝ) ≤ (n:ℝ)^11 := by
    unfold slots;push_cast
    nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ (n:ℝ)^10 by positivity),one_le_pow₀ hm (n:=10)]
  have ha : (atoms e n:ℝ) ≤ 2*(n:ℝ)^(40/e) := by
    rw [atoms,poly_eq _ hp]
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by
      linarith [Real.one_le_rpow hm (by positivity : 0 ≤ 40/e)])
  refine ⟨(process_ok G D W L w).2.trans (add_le_add hi ?_),?_⟩
  · rw [Reserve.width,Nat.cast_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hk' (sq_nonneg (n:ℝ)))
      (mul_le_mul ha hs (by positivity) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    ring
  rw [le_div_iff₀ hlog]
  nlinarith [mul_le_mul_of_nonneg_left hk hp.le]

end ReserveCost

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Machine
