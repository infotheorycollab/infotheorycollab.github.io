module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Sections
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Trajectory
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Probe
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Pointwise
public import Mathlib.Data.Finset.Sort

@[expose] public section
noncomputable section

/-! ## Bisection -/

/-! ## Bisection -/

open MeasureTheory Real Set Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule

def bisect (f : ℝ → ℝ) (t : ℝ) : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, x, y => (x,y)
  | m+1, x, y =>
    let z := (x+y)/2
    if f z ≤ t then bisect f t m z y else bisect f t m x z

theorem bracket (f : ℝ → ℝ) (t : ℝ) (m : ℕ) {x y : ℝ}
    (h : x ≤ y) (hx : f x ≤ t) (hy : t ≤ f y) :
    let z := bisect f t m x y
    x ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ y ∧ f z.1 ≤ t ∧ t ≤ f z.2 ∧
      z.2-z.1 = (y-x)/(2:ℝ)^m := by
  induction m generalizing x y with
  | zero => simp [bisect,h,hx,hy]
  | succ m ih =>
    rw [bisect]
    dsimp only
    split
    next hz =>
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih (by linarith) hz hy
      exact ⟨by linarith,h₂,h₃,h₄,h₅,by rw [h₆,pow_succ];ring⟩
    next hz =>
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih (by linarith) hx (le_of_not_ge hz)
      exact ⟨h₁,h₂,by linarith,h₄,h₅,by rw [h₆,pow_succ];ring⟩

def upper (f : ℝ → ℝ) (d H : ℝ) (x y t : ℝ) :=
  (bisect f t (Stage.Pivot.width (H/d)) x y).2

theorem approximate {f : ℝ → ℝ} {d H x y t c : ℝ}
    (hd : 0 < d) (hx : 0 ≤ x) (hy : y ≤ H) (h : x ≤ y) (hl : f x ≤ t) (hr : t ≤ f y)
    (hc : 0 ≤ c) (hC : ∀ v w, 0 ≤ v → v ≤ w → f w-f v ≤ c*(w-v)) :
    let z := upper f d H x y t
    x ≤ z ∧ z ≤ y ∧ t ≤ f z ∧ f z ≤ t+c*d := by
  have hp : 0 ≤ H := by linarith
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := bracket f t (Stage.Pivot.width (H/d)) h hl hr
  have hh : (y-x)/2^Stage.Pivot.width (H/d) ≤ d := by
    have hv := (Stage.Pivot.width_bound (div_nonneg hp hd.le)).1
    rw [div_le_iff₀ (by positivity),mul_comm]
    linarith [(div_le_iff₀ hd).mp (by linarith : H/d ≤ 2^Stage.Pivot.width (H/d))]
  unfold upper
  have hs := mul_le_mul_of_nonneg_left (h₆.trans_le hh) hc
  exact ⟨h₁.trans h₂,h₃,h₅,by linarith [hC _ _ (hx.trans h₁) h₂]⟩

structure Data (n : ℕ) where
  x : Fin n → ℝ
  peak : Fin n
  sorted : ∀ i, x i ≤ x peak
  dim : 1 ≤ (n:ℝ)
  pos : ∀ i, 0 < x i
  tr : ∑ i, x i ≤ 2*n

variable {n : ℕ} (A : Data n)

def f (s : ℝ) := (∑ i, Real.log (1+s*A.x i))/n
def p (s : ℝ) := Stage.weight A.x s A.peak
def rank (s : ℝ) := (∑ i, Stage.weight A.x s i)/p A s

theorem positive {s : ℝ} (hs : 0 ≤ s) (i : Fin n) :
    0 < Stage.weight A.x s i := by
  have := A.pos i
  unfold Stage.weight;positivity

theorem maximum {s : ℝ} (hs : 0 ≤ s) (i : Fin n) :
    Stage.weight A.x s i ≤ p A s := by
  have := A.pos i
  have := A.pos A.peak
  unfold p Stage.weight
  field_simp
  linarith [A.sorted i]

theorem monotone {s t : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) :
    f A t ≤ f A s := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  have := A.pos i
  exact Real.log_le_log (by positivity) (by gcongr)

theorem lipschitz (t s : ℝ) (ht : 0 ≤ t) (hs : t ≤ s) :
    f A s - f A t ≤ 2*(s-t) := by
  have hn : 0 < (n:ℝ) := by linarith [A.dim]
  rw [f,f,←sub_div,←Finset.sum_sub_distrib,div_le_iff₀ hn]
  calc
    _ ≤ ∑ i, (s-t)*A.x i := by
      apply Finset.sum_le_sum
      intro i _
      have := A.pos i
      have h₁ := ht.trans hs
      rw [← Real.log_div (by positivity) (by positivity)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
      linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) this.le)
        (mul_nonneg ht this.le)]
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left A.tr (sub_nonneg.mpr hs)]

theorem difference {s t : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) :
    Stage.gap A.x s t = f A s - f A t := by
  rw [f,f,←sub_div,←Finset.sum_sub_distrib]
  unfold Stage.gap Stage.avg
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := A.pos i
  have hi := ht.trans hs
  exact Real.log_div (by positivity) (by positivity)

theorem rank_gap (t s : ℝ) (ht : 0 ≤ t) (hs : t ≤ s) :
    0 ≤ rank A s-rank A t ∧ rank A s-rank A t ≤ 2*(n:ℝ)^2*(s-t) := by
  have hi := ht.trans hs
  have hb := A.pos A.peak
  have hm (i : Fin n) :
      Stage.weight A.x s i/p A s - Stage.weight A.x t i/p A t =
        (s-t)*(A.x i/A.x A.peak)*(A.x A.peak-A.x i) /
          ((1+s*A.x i)*(1+t*A.x i)) := by
    have := A.pos i
    unfold p Stage.weight
    field_simp;ring
  unfold rank
  simp only [Finset.sum_div,←Finset.sum_sub_distrib,hm]
  constructor
  · apply Finset.sum_nonneg
    intro i _
    have := A.pos i
    have hu := sub_nonneg.mpr (A.sorted i)
    have hv := sub_nonneg.mpr hs
    positivity
  have hu : A.x A.peak ≤ 2*n :=
    (Finset.single_le_sum (f:=A.x) (fun i _ => (A.pos i).le) (Finset.mem_univ A.peak)).trans A.tr
  calc
    _ ≤ ∑ _ : Fin n, (s-t)*1*(2*n) := by
      apply Finset.sum_le_sum
      intro i _
      have hz := sub_nonneg.mpr (A.sorted i)
      have hv := sub_nonneg.mpr hs
      have ha := A.pos i
      have hx : A.x i / A.x A.peak ≤ 1 := (div_le_one hb).mpr (A.sorted i)
      refine (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))).trans ?_
      have hw : A.x A.peak-A.x i ≤ 2*n := by linarith
      gcongr
    _ = _ := by simp;ring

def cut (s K : ℝ) := if rank A s ≤ K then s else if K ≤ rank A 0 then 0 else
  upper (rank A) (1/(2*(n:ℝ)^2)) s 0 s K

theorem cuts {s K : ℝ} (hs : 0 ≤ s) :
    0 ≤ cut A s K ∧ cut A s K ≤ s ∧
    (cut A s K < s → K ≤ rank A (cut A s K)) ∧
    (0 < cut A s K → rank A (cut A s K) ≤ K+1) := by
  unfold cut
  split
  next h => exact ⟨hs,le_rfl,fun h' => (lt_irrefl _ h').elim,fun _ => by linarith⟩
  next h =>
    split
    next h' => exact ⟨le_rfl,hs,fun _ => h',fun h'' => (lt_irrefl _ h'').elim⟩
    next h' =>
      have hn : 0 < (n:ℝ) := by linarith [A.dim]
      obtain ⟨h₁,h₂,h₃,h₄⟩ := approximate (f:=rank A)
        (d:=1/(2*(n:ℝ)^2)) (by positivity) le_rfl le_rfl hs
        (le_of_not_ge h') (le_of_not_ge h) (by positivity : 0 ≤ 2*(n:ℝ)^2)
        (fun t s ht hs => (rank_gap A t s ht hs).2)
      exact ⟨h₁,h₂,fun _ => h₃,fun _ => h₄.trans_eq (by field_simp)⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule

/-! ## Chop -/

open MeasureTheory Real Set Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule
variable {n : ℕ} (A : Data n)
structure Partition (A : Data n) where
  s : ℝ
  t : ℝ
  e : ℝ
  b : ℝ
  pos : 0 ≤ t
  endpt : t ≤ s
  dim : 2 ≤ (n:ℝ)
  eps : 0 < e
  tiny : e ≤ 1/20
  width : 0 < b
  enough : t < s → 4*b/e ≤ rank A t

namespace Partition
variable {A} (P : Partition A)
def Δ := Stage.stride P.e P.b n
def chop (x : ℝ) :=
  if f A x-f A P.t ≤ P.Δ then P.t else
    upper (f A) (P.Δ/(2*n)) P.s P.t x (f A x-P.Δ)
def knots : ℕ → ℝ
  | 0 => P.s
  | i+1 => P.chop (knots i)

theorem step_pos : 0 < P.Δ := by
  have hn : 0 < (n:ℝ) := by linarith [P.dim]
  have hb := P.width
  have hs : 0 < 1-8*P.e := by linarith [P.tiny]
  unfold Δ Stage.stride
  positivity

theorem chop_bounds {x : ℝ} (hx : P.t ≤ x) (hs : x ≤ P.s) :
    P.t ≤ P.chop x ∧ P.chop x ≤ x ∧
    f A x-f A (P.chop x) ≤ P.Δ ∧
    (P.t < P.chop x → (1-1/n)*P.Δ ≤ f A x-f A (P.chop x)) ∧
    (P.t < x → P.chop x < x) := by
  have hn : 0 < (n:ℝ) := by linarith [P.dim]
  have hd := P.step_pos
  unfold chop
  split
  next h => exact ⟨le_rfl,hx,h,by simp,id⟩
  next h =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := approximate (f:=f A) (d:=P.Δ/(2*n)) (t:=f A x-P.Δ)
      (by positivity) P.pos hs hx (by linarith) (by linarith) (by norm_num : (0:ℝ) ≤ 2)
      (lipschitz A)
    have hm : 2*(P.Δ/(2*n)) = P.Δ/n := by field_simp
    have hp : P.Δ/n < P.Δ := by rw [div_lt_iff₀ hn]; nlinarith [P.dim]
    refine ⟨h₁,h₂,by linarith,fun _ => by rw [sub_mul,one_mul,one_div,inv_mul_eq_div];linarith,?_⟩
    intro _
    apply lt_of_le_of_ne h₂
    intro he
    rw [he] at h₄
    linarith

theorem knots_bounds (i : ℕ) : P.t ≤ P.knots i ∧ P.knots i ≤ P.s := by
  induction i with
  | zero => exact ⟨P.endpt,le_rfl⟩
  | succ i ih =>
    have h := P.chop_bounds ih.1 ih.2
    exact ⟨h.1,h.2.1.trans ih.2⟩

theorem progress (i : ℕ) (hi : P.t < P.knots i) :
    i*((1-1/(n:ℝ))*P.Δ) ≤ f A P.s-f A (P.knots i) := by
  induction i with
  | zero => simp [knots]
  | succ i ih =>
    obtain ⟨hl,hu,_,hp,_⟩ := P.chop_bounds (P.knots_bounds i).1 (P.knots_bounds i).2
    rw [knots] at hi ⊢
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith [ih (hi.trans_le hu),hp hi]

theorem stop (N : ℕ) (hN : f A P.s ≤ (N:ℝ)*((1-1/(n:ℝ))*P.Δ)) :
    P.knots N = P.t := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (P.knots_bounds N).1
  have hh := P.progress N h
  have hx := h.trans_le (P.knots_bounds N).2
  have hn : 0 < (n:ℝ) := by linarith [P.dim]
  have hz := P.pos.trans_lt h
  have hc : 0 < f A (P.knots N) := by
    unfold f
    refine div_pos (Finset.sum_pos ?_ ⟨A.peak,Finset.mem_univ _⟩) hn
    intro i _
    exact Real.log_pos (lt_add_of_pos_right _ (mul_pos hz (A.pos i)))
  linarith

theorem rank_at {s : ℝ} (hs : P.t ≤ s) (ht : P.t < P.s) (j : Fin n) :
    4*P.b/P.e*Stage.weight A.x s j ≤ ∑ i, Stage.weight A.x s i := by
  have hh := rank_gap A P.t s P.pos hs
  have hp : 0 < p A s := positive A (P.pos.trans hs) _
  have hb := P.width
  have he := P.eps
  refine le_trans (mul_le_mul_of_nonneg_left (maximum A (P.pos.trans hs) j) (by positivity)) ?_
  rw [←le_div_iff₀ hp]
  exact (P.enough ht).trans (sub_nonneg.mp hh.1)

theorem assemble (L : ℝ) (hL : 0 < L) (U : Rotation n) (mesh : Bool) (N T : ℕ)
    (hT : f A P.s ≤ (T:ℝ)*((1-1/(n:ℝ))*P.Δ)) :
    ∃ Q : Encode.Plan n, Q.x = A.x ∧ Q.U = U ∧ Q.e = P.e ∧ Q.b = P.b ∧ Q.L = L ∧
      Q.N = N ∧ Q.mesh = mesh ∧ Q.length ≤ T ∧ Q.s 0 = P.s ∧ Q.s Q.length = P.t ∧
      Q.s = P.knots ∧ (∀ i, i < Q.length → P.t < Q.s i) ∧
      (∀ i, i < Q.length → i+1 < Q.length →
        (1-1/(n:ℝ))*P.Δ ≤ f A (Q.s i)-f A (Q.s (i+1))) := by
  have hw : ∃ i, P.knots i = P.t := ⟨T,P.stop T hT⟩
  let M := Nat.find hw
  have hm : P.knots M = P.t := Nat.find_spec hw
  have hi (i) (h : i < M) : P.t < P.knots i :=
    lt_of_le_of_ne (P.knots_bounds i).1 (Ne.symm (Nat.find_min hw h))
  have hv (i) (h : i < M) : P.t < P.s := (hi i h).trans_le (P.knots_bounds i).2
  have hn : 0 < (n:ℝ) := by linarith [P.dim]
  have hh (i) : 0 < Stage.avg (Stage.weight A.x (P.knots i)) :=
    div_pos (Finset.sum_pos (fun j _ => positive A (P.pos.trans (P.knots_bounds i).1) j)
      ⟨A.peak,Finset.mem_univ _⟩) hn
  have hw (i) (h : i < M) : Stage.Step A.x (P.knots i) (P.knots (i+1)) P.e P.b := by
    obtain ⟨hl,hu,hq,_,hd⟩ := P.chop_bounds (P.knots_bounds i).1 (P.knots_bounds i).2
    exact ⟨hn,fun i => (A.pos i).le,P.pos.trans hl,hd (hi i h),P.eps,P.tiny,P.width,hh i,
      P.rank_at (P.knots_bounds i).1 (hv i h), (difference A (P.pos.trans hl) hu).trans_le hq⟩
  refine ⟨⟨U,A.x,P.knots,P.e,P.b,L,M,N,mesh,hL,hh 0,hw,
    fun i h => P.rank_at (P.knots_bounds _).1 (hv i h)⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      Nat.find_min' _ (P.stop T hT),rfl,hm,rfl,hi,?_⟩
  exact fun i _ h =>
    (P.chop_bounds (P.knots_bounds i).1 (P.knots_bounds i).2).2.2.2.1 (hi _ h)

end Partition
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule

/-! ## Roots -/

open MeasureTheory Real Set Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule
variable {n : ℕ} (A : Data n) {L δ d s : ℝ}

def high (L δ : ℝ) := 2*Real.exp L/δ
def start (L δ d : ℝ) := upper (f A) (d/2) (high L δ) 0 (high L δ) L

theorem starts (hL : 0 < L) (hδ : 0 < δ) (hd : 0 < d) (hx : ∀ i, δ/2 ≤ A.x i) :
    0 < start A L δ d ∧ start A L δ d ≤ high L δ ∧
      L ≤ f A (start A L δ d) ∧ f A (start A L δ d) ≤ L+d := by
  have hp : 0 < high L δ := by unfold high;positivity
  have hn : 0 < (n:ℝ) := by linarith [A.dim]
  have hl : f A 0 = 0 := by simp [f]
  have hu : L ≤ f A (high L δ) := by
    rw [f,le_div_iff₀ hn]
    have hm (i : Fin n) : L ≤ Real.log (1+high L δ*A.x i) := by
      have hi := A.pos i
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (hx i) hp.le,
        show high L δ*(δ/2) = Real.exp L by unfold high;field_simp]
    simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hm i)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := approximate (d:=d/2) (by positivity) le_rfl le_rfl hp.le
    (hl.trans_le hL.le) hu (by norm_num : (0:ℝ) ≤ 2) (lipschitz A)
  refine ⟨lt_of_le_of_ne h₁ ?_,h₂,h₃,h₄.trans_eq (by ring)⟩
  intro he
  unfold start at he
  rw [←he,hl] at h₃
  linarith

theorem low (hs : 0 ≤ s) (hf : f A s ≤ L) (hd : 0 < δ) (hx : ∀ i, δ/2 ≤ A.x i) :
    δ/2*Real.exp (-L) ≤ distortion A.x s := by
  have hn : 0 < (n:ℝ) := by linarith [A.dim]
  have he (i : Fin n) :
      δ/2*Real.exp (-L)*(1+L-Real.log (1+s*A.x i)) ≤ A.x i/(1+s*A.x i) := by
    have hi := A.pos i
    have hp : 0 < 1+s*A.x i := by positivity
    have hh := Real.add_one_le_exp (L-Real.log (1+s*A.x i))
    have hm : 1+L-Real.log (1+s*A.x i) ≤ Real.exp (L-Real.log (1+s*A.x i)) := by linarith
    refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ δ/2*Real.exp (-L))).trans ?_
    rw [mul_assoc,←Real.exp_add,show -L+(L-Real.log (1+s*A.x i)) = -Real.log (1+s*A.x i)
      by ring,Real.exp_neg,Real.exp_log hp,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hx i) hp.le
  rw [distortion,le_div_iff₀ hn]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => he i)
  rw [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (by linarith [(div_le_iff₀ hn).mp hf]) (by positivity)

theorem high_rate (hs : 0 ≤ s) (hf : f A s ≤ L) (hx : (n:ℝ)/2 ≤ ∑ i, A.x i) :
    Real.exp (-(n*L))/2 ≤ distortion A.x s := by
  have hn : 0 < (n:ℝ) := by linarith [A.dim]
  have he (i : Fin n) : A.x i * Real.exp (-(n*L)) ≤ A.x i/(1+s*A.x i) := by
    have hi := A.pos i
    have hh := (Finset.single_le_sum (f:=fun j => Real.log (1+s*A.x j))
      (fun j _ => Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hs (A.pos j).le)))
      (Finset.mem_univ i)).trans ((div_le_iff₀ hn).mp hf)
    rw [Real.exp_neg,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hi.le (by positivity)
      ((Real.log_le_iff_le_exp (by positivity)).mp (hh.trans_eq (mul_comm _ _)))
  rw [distortion,le_div_iff₀ hn]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => he i)
  rw [←Finset.sum_mul]
  linarith [mul_le_mul_of_nonneg_right hx (Real.exp_pos (-(n*L))).le]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule

/-! ## LargeModes -/

open MeasureTheory Real Set Filter
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule

variable {n k l : ℕ} {s e K : ℝ} {A : Data n} {u : Block.Basis k l n}
structure Modes (A : Data n) (s e : ℝ) (u : Block.Basis k l n) : Prop where
  nonneg : 0 ≤ s
  pos : 0 < e
  tiny : e ≤ 1/20
  big : ∀ i, e ≤ s*A.x (u (.inl i))
  small : ∀ j, s*A.x (u (.inr j)) < e
  sorted : Antitone (fun i => A.x (u (.inl i)))

theorem split_axes (hs : 0 ≤ s) (he : 0 < e) (hu : e ≤ 1/20) (hx : Antitone A.x) :
    ∃ k l, ∃ u : Block.Basis k l n, Modes A s e u ∧
      StrictMono (fun i => u (.inl i)) ∧ StrictMono (fun j => u (.inr j)) := by
  let P := fun i => e ≤ s*A.x i
  let S := Finset.univ.filter P
  let L := S.orderIsoOfFin rfl
  let T := Finset.univ.filter (fun i => ¬P i)
  let R := T.orderIsoOfFin rfl
  let w : T ≃ {i // ¬P i} := Equiv.subtypeEquiv (Equiv.refl _)
    (fun i => by simp [T])
  let v : S ≃ {i // P i} := Equiv.subtypeEquiv (Equiv.refl _)
    (fun i => by simp [S])
  let u := (Equiv.sumCongr (L.toEquiv.trans v) (R.toEquiv.trans w)).trans (Equiv.sumCompl P)
  refine ⟨_,_,u,⟨hs,he,hu,fun i => (v (L i)).2,fun j => lt_of_not_ge (w (R j)).2,?_⟩,
    fun _ _ h => L.strictMono h,fun _ _ h => R.strictMono h⟩
  exact fun _ _ h => hx (L.monotone h)

namespace Modes
variable (M : Modes A s e u)
include M

theorem active (hk : 0 < (k:ℝ)) : 0 < s := by
  have i : Fin k := ⟨0,by exact_mod_cast hk⟩
  exact pos_of_mul_pos_left (M.pos.trans_le (M.big i)) (A.pos _).le

theorem big_floor (i : Fin k) :
    e/(1+e)*p A s ≤ Stage.weight A.x s (u (.inl i)) := by
  have he := M.pos
  have hs := M.nonneg
  let j := u (.inl i)
  have hj := A.pos j
  have hv : e ≤ s*A.x j := M.big i
  have hp : 0 < p A s := positive A hs _
  have h₁ : s*p A s ≤ 1 := by
    have ht := A.pos A.peak
    unfold p Stage.weight
    field_simp;linarith
  change _ ≤ Stage.weight A.x s j
  unfold Stage.weight
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith [mul_le_mul_of_nonneg_right hv hp.le,mul_le_mul_of_nonneg_right h₁ hj.le,
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg he.le hj.le)]

theorem small_ceiling (j : Fin l) :
    A.x (u (.inr j)) ≤ (1+e)*Stage.weight A.x s (u (.inr j)) := by
  have hs := M.nonneg
  have hj := A.pos (u (.inr j))
  unfold Stage.weight
  field_simp
  linarith [M.small j]

theorem counts (_hk : 0 < (k:ℝ)) (hK : 2 ≤ K) (h : rank A s ≤ K+1) :
    (k:ℝ) ≤ 2*K/e ∧ (∑ j, A.x (u (.inr j))) ≤ 2*p A s*K := by
  have hp : 0 < p A s := positive A M.nonneg _
  have he := M.pos
  have hl := M.tiny
  have hK' : 0 < K := by linarith
  rw [rank,div_le_iff₀ hp,← Equiv.sum_comp u,Fintype.sum_sum_type] at h
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => M.big_floor i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => M.small_ceiling j)
  rw [← Finset.mul_sum] at h₂
  have hh : (k:ℝ)*(e/(1+e)*p A s) ≤ (K+1)*p A s :=
    h₁.trans (le_trans (le_add_of_nonneg_right (Finset.sum_nonneg
      fun _ _ => (positive A M.nonneg _).le)) h)
  constructor
  · field_simp at hh ⊢
    nlinarith [mul_le_mul_of_nonneg_right hl hK'.le]
  refine h₂.trans ((mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ => (positive A M.nonneg _).le)).trans h)
      (by positivity : 0 ≤ 1+e)).trans ?_)
  have hx : (1+e)*(K+1) ≤ 2*K := by nlinarith [mul_le_mul_of_nonneg_right hl hK'.le]
  linarith [mul_le_mul_of_nonneg_right hx hp.le]

theorem pointwise (z : Fin n → ℝ) :
    let F := Stage.energy (Stage.weight A.x s) z
    let y := fun i => z (u (.inl i))
    let r := fun j => z (u (.inr j))
    let a := fun j => A.x (u (.inr j))
    Stage.Pivot.len y^2 ≤ 2*n/(e*p A s)*F ∧ quad a r/n ≤ (1+e)*F := by
  have hn : 0 < (n:ℝ) := by linarith [A.dim]
  have hp : 0 < p A s := positive A M.nonneg _
  have he := M.pos
  let W := fun i => Stage.weight A.x s i*(z i)^2
  have hw (i) : 0 ≤ W i := mul_nonneg (positive A M.nonneg i).le (sq_nonneg _)
  have h₁ (i : Fin k) : e/2*p A s*(z (u (.inl i)))^2 ≤ W (u (.inl i)) := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (M.big_floor i)) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left he.le (by positivity)
      (by linarith [M.tiny])) hp.le
  have h₂ (j : Fin l) : A.x (u (.inr j))*(z (u (.inr j)))^2 ≤ (1+e)*W (u (.inr j)) := by
    simpa [W,mul_assoc] using mul_le_mul_of_nonneg_right (M.small_ceiling j)
      (sq_nonneg (z (u (.inr j))))
  intro F y r a
  have hf : F = ((∑ i, W (u (.inl i)))+(∑ j, W (u (.inr j))))/n := by
    change (∑ i, W i)/n = _
    rw [←Equiv.sum_comp u W,Fintype.sum_sum_type]
  rw [hf]
  constructor
  · rw [Stage.Pivot.len_sq]
    have h₃ := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h₁ i
    rw [←Finset.mul_sum] at h₃
    unfold y
    field_simp
    linarith [Finset.sum_nonneg (s:=Finset.univ) (fun j _ => hw (u (.inr j)))]
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right (le_trans (Finset.sum_le_sum (fun j _ => h₂ j)) ?_) hn.le
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (Finset.sum_nonneg fun i _ => hw _)) (by positivity)

end Modes
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule

/-! ## Solve -/

open MeasureTheory Real Set Filter Matrix
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot
variable {k : ℕ} {n b p D C e s R : ℝ} {a : Vec k} {G U : Mat k}
  {β y : Vec k} {r : Fin k → ℤ}

theorem upper_bound (h : Params n e D b p a)
    (hg : Good (Real.sqrt n • G) (Real.sqrt b)) {L : Mat k}
    (hl : LU G L U) (i : Fin k) :
    Real.sqrt b/Real.sqrt n ≤ U i i ∧ U i i ≤ 2*Real.sqrt b / Real.sqrt n := by
  obtain ⟨M,V,hv,hu,hb,_⟩ := factor hg
  have hh : LU (Real.sqrt n • G) L (Real.sqrt n • U) := by
    refine ⟨hl.lower,hl.unit,?_,?_⟩
    · intro i j hij
      simp [hl.upper hij]
    rw [Matrix.mul_smul,hl.eq]
  obtain ⟨_,ht⟩ := hu _ _ hh
  have hx := (hb i).2
  rw [←ht,Matrix.smul_apply,smul_eq_mul] at hx
  have hn := Real.sqrt_pos.mpr h.dim
  exact ⟨(div_le_iff₀' hn).mpr hx.1,(le_div_iff₀' hn).mpr hx.2⟩

def unscale (n : ℝ) (H : Mat k) := (Real.sqrt n)⁻¹ • H

structure Solver (a : Vec k) (n e D b : ℝ) (G : Mat k) where
  L : Mat k
  U : Mat k
  r : Fin k → ℤ
  lu : LU G L U
  range : ∀ i, (2:ℝ)^(r i) ∈ Set.Ioc (tolerance n e D a i/(4*U i i))
    (tolerance n e D a i/(2*U i i))
  accurate : ∀ y, Loss a (G *ᵥ quant U (L⁻¹ *ᵥ y) (fun i => (2:ℝ)^(r i))-y) n ≤ e/64*D

theorem exists_solver (h : Params n e D b p a)
    (hg : Good (Real.sqrt n • G) (Real.sqrt b)) : Nonempty (Solver a n e D b G) := by
  obtain ⟨L,U,r,h₁,_,h₃,h₄⟩ := back_substitution h hg
  exact ⟨⟨L,U,r,h₁,h₃,h₄⟩⟩

def Solver.m (S : Solver a n e D b G) (y : Vec k) :=
  back S.U (S.L⁻¹ *ᵥ y) (fun i => (2:ℝ)^(S.r i))

def recover (m r : Fin k → ℤ) : Vec k := fun i => (m i:ℝ)*2^r i

theorem Solver.decode (S : Solver a n e D b G) (y : Vec k) :
    Loss a (G *ᵥ recover (S.m y) S.r-y) n ≤ e/64*D :=
  S.accurate y

theorem Solver.size (S : Solver a n e D b G)
    (h : Params n e D b p a) (u : Budget n e b D C a)
    (hg : Good (Real.sqrt n • G) (Real.sqrt b))
    (hy : len y^2 ≤ n^2*C*D/(e*p)) (hs : 0 ≤ s)
    (ha : ∀ i, a i/p ≤ 1+s*a i)
    (hR : (∑ i, Real.log (1+s*a i)) ≤ R) (hR' : R ≤ n^2) :
    (∀ i, |(S.r i:ℝ)| < 2^width (4*n^2) ∧ (payload (S.m y i):ℝ) < 2^width (4*n^2) ∧
      |(S.m y i:ℝ)| < 2^payload (S.m y i)) ∧
    (bitCost (n^2) (S.m y):ℝ) ≤ R/(2*Real.log 2) + 30*k*Real.log n :=
  packet h u (stable h.dim h.budget hg rfl) (S.decode y) hy hs
    (upper_bound h hg S.lu) S.range (m:=S.m y) (fun _ => rfl) ha hR hR'

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot

/-! ## Output -/

open MeasureTheory ProbabilityTheory Real Set Filter Matrix WithLp
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block
open Stage.Pivot
variable {k n K B l : ℕ}

def word (mesh : Bool) (f : Fin k ↪ Fin K) (x : Source K B n) (q : Fin k → Fin B)
    (β : Vec k) (i : Fin n) :=
  (∑ j, β j*store mesh (sectionAt (f j) x) (i,q j))/Real.sqrt n

theorem word_value (mesh : Bool) (f : Fin k ↪ Fin K) (x : Source K B n)
    (q : Fin k → Fin B) (β : Vec k) (U : Rotation n) (i : Fin n) :
    frame U (word mesh f x q β) i =
      (∑ j, β j*projected mesh f U x i j (q j))/Real.sqrt n := by
  have hh (z : Vec n) : frame U z i = lin (axis U i) z := by
    simpa [lin,col,Fintype.sum_prod_type] using
      (row_value U i (fun ij : Fin n × Fin 1 => z ij.1) 0).symm
  rw [hh]
  simp only [word,lin,mul_div_assoc',←Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [projected,hh,lin,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [NeZero B]
theorem split_distortion (mesh : Bool) (f : Fin k ↪ Fin K) (u : Basis k l n) (U : Rotation n)
    (x : Source K B n) (a z : Vec n) (β : Vec k) :
    let q := winners mesh f u U x
    let G := unscale n (top mesh f u U x)
    let y := fun i => z (u (.inl i))
    let r := fun i => z (u (.inr i))
    let Z := bottom mesh f u U x
    quad a (z-frame U (word mesh f x q β))/n =
      Loss (fun i => a (u (.inl i))) (G *ᵥ β-y) n +
      quad (fun i => a (u (.inr i))) (fun i => r i-imageAt (toLp 2 β) Z i/Real.sqrt n)/n := by
  intro q G y r Z
  rw [quad,←Equiv.sum_comp u,Fintype.sum_sum_type,add_div]
  congr 1
  · unfold Loss
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.sub_apply,Pi.sub_apply,word_value,sub_sq_comm]
    simp [G,unscale,Matrix.mulVec,dotProduct,top,q,y,div_eq_inv_mul,Finset.mul_sum,
      mul_comm,mul_left_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply,word_value]
  rfl

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Block

namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule.Modes
open Stage.Pivot
variable {k l n K B : ℕ} {A : Data n} {s e p D b : ℝ} {u : Block.Basis k l n}
  (M : Modes A s e u)
include M

theorem params (hk : 0 < (k:ℝ)) (hd : 0 < D) (hb : 0 < b) :
    Params n e D b (Schedule.p A s) (fun i => A.x (u (.inl i))) := by
  have hp : 0 < Schedule.p A s := positive A M.nonneg _
  have he := M.pos
  refine ⟨hk,by linarith [A.dim],he,M.tiny,hd,hp,hb,M.sorted,fun i =>
    le_trans ?_ ((M.big_floor i).trans ?_)⟩
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left he.le (by positivity)
      (by linarith [M.tiny])) hp.le
  have hh := A.pos (u (.inl i))
  unfold Stage.weight
  exact div_le_self hh.le (le_add_of_nonneg_right (mul_nonneg M.nonneg hh.le))

theorem rest (j : Fin l) :
    0 ≤ A.x (u (.inr j)) ∧ A.x (u (.inr j)) ≤ 2*Schedule.p A s := by
  have he := M.pos
  refine ⟨(A.pos _).le,(M.small_ceiling j).trans ?_⟩
  exact mul_le_mul (by linarith [M.tiny]) (maximum A M.nonneg _) (positive A M.nonneg _).le
    (by norm_num)

theorem remain_rate :
    (∑ i : Fin k, Real.log (1+s*A.x (u (.inl i)))) ≤ n*f A s ∧
    ∀ i : Fin k, A.x (u (.inl i))/Schedule.p A s ≤ 1+s*A.x (u (.inl i)) := by
  have hn : 0 < (n:ℝ) := by linarith [A.dim]
  have hs := M.nonneg
  constructor
  · rw [f,mul_div_cancel₀ _ hn.ne',← Equiv.sum_comp u,Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hs (A.pos _).le)))
  intro i
  have hp : 0 < Schedule.p A s := positive A hs _
  have hv := A.pos (u (.inl i))
  rw [div_le_iff₀ hp,mul_comm _ (Schedule.p A s)]
  exact (div_le_iff₀ (by positivity)).mp (maximum A hs (u (.inl i)))

variable [NeZero B] {mesh : Bool} {x : Block.Source K B n} {U : Rotation n}
  {g : Fin k ↪ Fin K}

theorem finish (hk : 0 < (k:ℝ)) (hd : 0 < D) (hb : 0 < b)
    (hv : Block.admissible mesh g u U (fun j => A.x (u (.inr j))) b e (Schedule.p A s) x)
    (S : Solver (fun i => A.x (u (.inl i))) n e D b
      (unscale n (Block.top mesh g u U x))) (z : Vec n) :
    let y := fun i => z (u (.inl i))
    let v := recover (S.m y) S.r
    quad A.x (z-Block.frame U (Block.word mesh g x (Block.winners mesh g u U x) v))/n ≤
      (1+5*e/2)*Stage.energy (Stage.weight A.x s) z+e/32*D := by
  have h := M.params hk hd hb
  have hn := Real.sqrt_pos.mpr h.dim
  have hh := stable h.dim hb hv.1.2.2.2 (G:=unscale n (Block.top mesh g u U x))
    (by unfold unscale; rw [smul_inv_smul₀ hn.ne'])
  obtain ⟨hy,hr⟩ := M.pointwise z
  have hf : 0 ≤ Stage.energy (Stage.weight A.x s) z :=
    div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (positive A M.nonneg i).le
      (sq_nonneg _)) h.dim.le
  intro y v
  rw [Block.split_distortion]
  exact Finish.distortion h hh (S.decode y) hf hy (fun _ => (A.pos _).le)
    (fun i => z (u (.inr i))) hr hv.2

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Schedule.Modes

/-! ## Performance -/

/-! ## Performance -/

open MeasureTheory Real Filter Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Plan
open Stage.Pivot Sections
variable {n B M t : ℕ} {e L D c A X Y C F : ℝ}
variable (P : Plan n)

def startAt (w : Vec n) : State n := (0,Block.frame P.U w)
def fails (u : ℝ) (Z : Fin t → Row n B) : Set (Vec n) :=
  {w | u ≤ Pool.count (P.machine B) t (P.startAt w) Z}

theorem start_measurable : Measurable P.startAt := by
  unfold startAt Block.frame;fun_prop

theorem fail_measurable (u : ℝ) (Z : Fin t → Row n B) :
    MeasurableSet (P.fails u Z) :=
  measurableSet_le measurable_const
    ((Pool.count_measurable (P.machine B) t).comp (P.start_measurable.prodMk measurable_const))

def atSource (w : Vec n) := Stage.energy (P.weights 0) (Block.frame P.U w)
def transcript (Z : Fin t → Row n B) (w : Vec n) := (P.run t (P.startAt w) Z).2
def residual (Z : Fin t → Row n B) (w : Vec n) := (P.run t (P.startAt w) Z).1.2

theorem reconstruction (Z : Fin t → Row n B) (w : Vec n) :
    P.residual Z w = Block.frame P.U
      (w-reproduce P.mesh P.e P.b P.L P.changes P.length t 0 Z (P.transcript Z w)) := by
  have h := P.replay t (P.startAt w) Z
  change P.residual Z w = Block.frame P.U w - Block.frame P.U
      (reproduce P.mesh P.e P.b P.L P.changes P.length t 0 Z (P.transcript Z w)) at h
  rw [h]
  ext; simp [Block.frame]

theorem succeeds (hl : P.Limit C F) (he : 0 < P.e) (hb : 0 < P.b)
    (Z : Fin t → Row n B) (w : Vec n) (hw : P.atSource w ≤ F)
    {u : ℝ} (ht : u+P.length ≤ t) (hs : w ∉ P.fails u Z) :
    (P.run t (P.startAt w) Z).1.1 = P.length ∧
    (∀ i, fits C P.e (P.transcript Z w i)) ∧
    Stage.energy (P.weights P.length) (P.residual Z w) ≤
      P.atSource w + P.e/(2*(n:ℝ)^2)*P.target := by
  have hh : P.Limit C (P.atSource w) := by
    refine ⟨hl.cost,le_trans ?_ hl.bound⟩
    gcongr
  have ht' := (lt_of_not_ge hs).trans_le (le_sub_iff_add_le.mpr ht)
  obtain ⟨ha,hf,hd⟩ := P.completed hh t (Block.frame P.U w) le_rfl Z ht'
  refine ⟨ha,hf,hd.trans (add_le_add_right ?_ _)⟩
  rcases P.expense hl.cost _ le_rfl with h|h
  · exact h
  rw [h,spent,Finset.range_zero,Finset.sum_empty]
  have hh' : 0 < P.target := P.Dpos
  positivity

theorem across {I : Type} [Fintype I] (ν : I → Measure (Vec n)) [∀ i, IsProbabilityMeasure (ν i)]
    (Q : I → Plan n) (h : Amplifies L e Y X D A c n M)
    (hc : (Fintype.card I:ℝ) ≤ Real.exp Y)
    (hr : ∀ i, reliability n B (Q i).N (Q i).e (Q i).b (Real.exp (-D)) (Q i).mesh) :
    (Pool.draws (Pool.draws (columns n B) (pool L e n)) M).real
      {Z | ¬∀ i, ∃ j, (ν i).real ((Q i).fails (pad L e n) (Z j)) ≤ Real.exp (-c)} ≤
      Real.exp (-X) := by
  have hh := Pool.pooled (columns n B) M (pool L e n) ν (fun i => (Q i).machine B)
    (fun i => (Q i).startAt) (fun _ => univ)
    (fun i => (Q i).start_measurable) (fun _ => MeasurableSet.univ) (c:=c) h.positive
    h.padding.le h.poolsize h.margin h.nonneg hc h.copies
    (fun i => (Q i).reliable_step (hr i) (Real.exp_pos _).le)
  simpa only [fails,mem_univ,true_and] using hh

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode.Plan

/-! ## Isotropic -/

open MeasureTheory ProbabilityTheory Real Filter Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
open Stage.Pivot
variable {n : ℕ} {ν : Measure (Vec n)} {C : ℝ}

theorem fourth (i : Fin n) : ∫ w : Fin n → ℝ, (w i)^4 ∂law n = 3 := by
  rw [law,integral_comp_eval (X:=fun _ : Fin n => ℝ) (μ:=fun _ => gaussianReal 0 1)
    (i:=i) (f:=fun x : ℝ => x^4) (by fun_prop)]
  have hm := iteratedDeriv_mgf_zero (X:=fun x : ℝ => x) (μ:=gaussianReal 0 1) (by simp) 4
  refine hm.symm.trans ?_
  rw [mgf_fun_id_gaussianReal,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one]
  simp only [zero_mul,zero_add,NNReal.coe_one,one_mul]
  let f := fun t : ℝ => Real.exp (t^2/2)
  have h (t : ℝ) : HasDerivAt f (t*f t) t := by
    convert (((hasDerivAt_id' t).pow 2).div_const 2).exp using 1
    unfold f; norm_num;ring
  have h₁ : deriv f = fun t => t*f t := funext fun t => (h t).deriv
  have h₂ : deriv (fun t => t*f t) = fun t => (1+t^2)*f t := by
    ext t;erw [((hasDerivAt_id' t).mul (h t)).deriv];ring
  have h₃ : deriv (fun t => (1+t^2)*f t) = fun t => (3*t+t^3)*f t := by
    ext t;erw [((((hasDerivAt_id' t).pow 2).const_add 1).mul (h t)).deriv];norm_num;ring
  change deriv (deriv (deriv (deriv f))) 0 = 3
  rw [h₁,h₂,h₃]
  erw [((((hasDerivAt_id' (0:ℝ)).const_mul 3).add
    ((hasDerivAt_id' (0:ℝ)).pow 3)).mul (h 0)).deriv]
  norm_num [f]

/-- The unit-direction formulation tests all rotated coordinate axes.
Rank-one metrics give necessity of the fourth-moment bound. -/
structure Isotropic (ν : Measure (Vec n)) (C : ℝ) : Prop where
  second : ∀ (U : Rotation n) i, ∫ w, (Block.frame U w i)^2 ∂ν = 1
  fourth : ∀ (U : Rotation n) i, Integrable (fun w => (Block.frame U w i)^4) ν
  bound : ∀ (U : Rotation n) i, (∫ w, (Block.frame U w i)^4 ∂ν) ≤ C

theorem gaussian_iso (n : ℕ) : Isotropic (law n) 3 := by
  have h (U : Rotation n) (i : Fin n) (m : ℕ) :
      ∫ w, (Block.frame U w i)^m ∂law n = ∫ w : Vec n, (w i)^m ∂law n := by
    have hh := Block.frame_law U
    conv => rhs; rw [← hh.map_eq,integral_map hh.measurable.aemeasurable (((measurable_pi_apply i).pow_const m).aestronglyMeasurable)]
  exact ⟨fun U i => (h U i 2).trans (second i),
    fun U i => Integrable.of_integral_ne_zero (((h U i 4).trans (fourth i)).trans_ne (by norm_num)),
    fun U i => ((h U i 4).trans (fourth i)).le⟩

def lossAt (a : Vec n) (U : Rotation n) (w : Vec n) :=
  quad a (Block.frame U w)/n

theorem Isotropic.mean (h : Isotropic ν C) (U : Rotation n) (a : Vec n) :
    Integrable (lossAt a U) ν ∧ (∫ w, lossAt a U w ∂ν) = Stage.avg a := by
  have hi (i : Fin n) : Integrable (fun w => a i*(Block.frame U w i)^2) ν :=
    (Integrable.of_integral_ne_zero ((h.second U i).trans_ne one_ne_zero)).const_mul _
  refine ⟨(integrable_finsetSum _ (fun i _ => hi i)).div_const _,?_⟩
  unfold lossAt quad Stage.avg
  rw [integral_div,integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul,h.second,mul_one]

theorem square_quad (a x : Vec n) (ha : ∀ i, 0 ≤ a i) :
    quad a x ^2 ≤ (∑ i, a i)*(∑ i, a i*(x i)^4) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (a i)*(x i)^2)
  simp only [←mul_assoc,←sq,mul_pow,Real.sq_sqrt (ha _),←pow_mul] at h
  exact h

theorem Isotropic.moment (h : Isotropic ν C) (U : Rotation n)
    (a : Vec n) (ha : ∀ i, 0 ≤ a i) :
    Integrable (fun w => lossAt a U w ^2) ν ∧
      (∫ w, lossAt a U w ^2 ∂ν) ≤ Stage.avg a ^2*C := by
  let g := fun (i : Fin n) (w : Vec n) => a i*(Block.frame U w i)^4
  let t := ∑ i, a i
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => ha i
  have hg (i) : Integrable (g i) ν := (h.fourth U i).const_mul _
  have hh : Integrable (fun w => t*(∑ i, g i w)/(n:ℝ)^2) ν :=
    ((integrable_finsetSum _ (fun i _ => hg i)).const_mul _).div_const _
  have hx (w) : lossAt a U w ^2 ≤ t*(∑ i, g i w)/(n:ℝ)^2 := by
    rw [lossAt,div_pow]
    exact div_le_div_of_nonneg_right (square_quad a _ ha) (sq_nonneg _)
  have hi : Integrable (fun w => lossAt a U w ^2) ν := by
    refine hh.mono' ((h.mean U a).1.aestronglyMeasurable.pow 2) (Eventually.of_forall fun w => ?_)
    simpa using hx w
  refine ⟨hi,(integral_mono hi hh hx).trans ?_⟩
  rw [integral_div,integral_const_mul,integral_finsetSum _ (fun i _ => hg i)]
  have hb : (∑ i, ∫ w, g i w ∂ν) ≤ t*C := by
    unfold g t
    rw [Finset.sum_mul]
    simp_rw [integral_const_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.bound U i) (ha i)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb ht) (sq_nonneg _)).trans_eq ?_
  change _ = (t/(n:ℝ))^2*C
  ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Fallback -/

open MeasureTheory ProbabilityTheory Real Filter Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
open Stage.Pivot
variable {n B t : ℕ} {ν : Measure (Vec n)} [IsProbabilityMeasure ν] {C : ℝ}
variable (P : Encode.Plan n) {L u F : ℝ}

theorem nonneg_loss {a : Vec n} (ha : ∀ i, 0 ≤ a i) (U : Rotation n) (w : Vec n) :
    0 ≤ lossAt a U w :=
  div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)) (Nat.cast_nonneg _)

def rejected (Z : Fin t → Encode.Row n B) (F u : ℝ) :=
  {w | F < P.atSource w} ∪ P.fails u Z

theorem meas_rejected (Z : Fin t → Encode.Row n B) (F u : ℝ) :
    MeasurableSet (rejected P Z F u) := by
  have hh : Measurable P.atSource := by
    unfold Encode.Plan.atSource Stage.energy Stage.avg Block.frame
    fun_prop
  exact (measurableSet_lt measurable_const hh).union (P.fail_measurable u Z)

theorem cutoff_iso (h : Isotropic ν C) (hc : 3 ≤ C) (hn : 0 < (n:ℝ))
    (ha : ∀ i, 0 ≤ P.weights 0 i) (ht : P.target ≤ 2)
    (Z : Fin t → Encode.Row n B) (hf : ν.real (P.fails u Z) ≤ Real.exp (-(2*Real.log n))) :
    ν.real (rejected P Z n u) ≤ 5*C/(n:ℝ)^2 := by
  have hh : Measurable P.atSource := by
    unfold Encode.Plan.atSource Stage.energy Stage.avg Block.frame
    fun_prop
  obtain ⟨hi,hm⟩ := h.moment P.U _ ha
  have hl : 0 < P.target := P.Dpos
  have hw : ν.real {w | (n:ℝ) < P.atSource w} * (n:ℝ)^2 ≤ P.target^2*C := by
    let s := {w | (n:ℝ) < P.atSource w}
    have hs : MeasurableSet s := measurableSet_lt measurable_const hh
    have hg := (integrable_const (μ:=ν) ((n:ℝ)^2)).indicator hs
    have hv := integral_mono hg hi (show s.indicator (fun _ => (n:ℝ)^2) ≤
      (fun w => lossAt (P.weights 0) P.U w ^2) by
        intro w
        by_cases hw : w ∈ s
        · rw [indicator_of_mem hw]
          exact pow_le_pow_left₀ hn.le (le_of_lt hw) _
        rw [indicator_of_notMem hw];exact sq_nonneg _)
    rw [integral_indicator hs,setIntegral_const,smul_eq_mul] at hv
    exact hv.trans hm
  rw [show Real.exp (-(2*Real.log n)) = 1/(n:ℝ)^2 by
    rw [Real.exp_neg,two_mul,Real.exp_add,Real.exp_log hn,one_div,sq]] at hf
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((le_div_iff₀ (by positivity)).mpr hw) hf).trans ?_)
  rw [← add_div]
  have hb := mul_le_mul_of_nonneg_right (show P.target^2 ≤ 4 by nlinarith) (by linarith : 0 ≤ C)
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem cutoff_gaussian (_hL : 0 < L) (hn : 0 < (n:ℝ)) (hm : 1 ≤ (n:ℝ)*L)
    (ha : ∀ i, 0 ≤ P.weights 0 i) (Z : Fin t → Encode.Row n B)
    (hf : (law n).real (P.fails u Z) ≤ Real.exp (-(20*n*L))) :
    (law n).real (rejected P Z (40*n*L*P.target) u) ≤ 3*Real.exp (-(10*n*L)) := by
  let a := P.weights 0
  let q := ∑ i, a i
  have hq : 0 < q := by
    have hh : 0 < q/(n:ℝ) := P.Dpos
    rw [lt_div_iff₀ hn,zero_mul] at hh
    exact hh
  have hh := quadratic_tail a ha (show 0 < 1/(4*q) by positivity)
    (fun i => by
      have ht : a i ≤ q := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
      field_simp;linarith) (40*n*L*q)
  have htail : (law n).real {w | 40*n*L*P.target < P.atSource w} ≤
      Real.exp (1/2-10*n*L) := by
    have h := Block.frame_law P.U
    let S := {w : Vec n | 40*n*L*q ≤ quad a w}
    have ht : (law n).real (Block.frame P.U ⁻¹' S) ≤ (law n).real S := by
      rw [measureReal_def,measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        ((Measure.le_map_apply h.measurable.aemeasurable S).trans_eq (by rw [h.map_eq]))
    refine (measureReal_mono ?_).trans (ht.trans (hh.trans_eq ?_))
    · intro w hw
      change 40*n*L*(q/(n:ℝ)) < quad a (Block.frame P.U w)/n at hw
      rw [←mul_div_assoc,div_lt_div_iff_of_pos_right hn] at hw
      exact hw.le
    congr 1
    change -(1/(4*q))*(40*n*L*q-2*q) = _
    field_simp;ring
  refine (measureReal_union_le _ _).trans ((add_le_add htail hf).trans ?_)
  rw [sub_eq_add_neg,Real.exp_add]
  have h₁ : Real.exp (1/2) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-(10*n*L))).le,
    Real.exp_le_exp.mpr (show -(20*n*L) ≤ -(10*n*L) by linarith)]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Expectation -/

open MeasureTheory ProbabilityTheory Real Filter Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian
open Stage.Pivot
variable {n B t : ℕ} {ν : Measure (Vec n)} [IsProbabilityMeasure ν] {C Y F u : ℝ}
  {P : Encode.Plan n} {Z : Fin t → Encode.Row n B}

structure Effective (P : Encode.Plan n) (Z : Fin t → Encode.Row n B) (F u : ℝ)
    (d : Vec n → ℝ) : Prop where
  measurable : Measurable d
  nonneg : ∀ w, 0 ≤ d w
  outside : ∀ w, w ∈ rejected P Z F u → d w ≤ lossAt P.x P.U w
  inside : ∀ w, w ∉ rejected P Z F u →
    d w ≤ (1+5*P.e/2)*P.atSource w + P.e/8*P.target

theorem Isotropic.expected (h : Isotropic ν C) (hc : 0 ≤ C)
    (he : 0 < P.e) (hx : ∀ i, 0 ≤ P.x i) (ha : ∀ i, 0 ≤ P.weights 0 i)
    (ht : Stage.avg P.x ≤ 2) (hy : 0 ≤ Y) (hf : 4*C*ν.real (rejected P Z F u) ≤ Y^2)
    {d : Vec n → ℝ} (hd : Effective P Z F u d) :
    Integrable d ν ∧ (∫ w, d w ∂ν) ≤ (1+3*P.e)*P.target + Y := by
  let S := rejected P Z F u
  let q := lossAt P.x P.U
  let a := fun w => (1+5*P.e/2)*P.atSource w + P.e/8*P.target
  have hs : MeasurableSet S := meas_rejected P Z F u
  have hq := (h.mean P.U P.x).1
  have hil : Integrable (S.indicator q) ν := hq.indicator hs
  have hfb : (∫ w, S.indicator q w ∂ν) ≤ Y := by
    obtain ⟨hi,hm⟩ := h.moment P.U _ hx
    have he : (fun w => S.indicator (fun _ => (1:ℝ)) w ^2) =
        S.indicator (fun _ => (1:ℝ)) := by
      ext w;by_cases hw : w ∈ S <;> simp [hw]
    have h₁ : Integrable (fun w => S.indicator (fun _ => (1:ℝ)) w ^2) ν := by
      rw [he]
      exact (integrable_const (μ:=ν) (1:ℝ)).indicator hs
    have h₂ : (fun w => q w * S.indicator (fun _ => (1:ℝ)) w) = S.indicator q := by
      ext w;by_cases hw : w ∈ S <;> simp [hw]
    have h₃ : Integrable (fun w => q w * S.indicator (fun _ => (1:ℝ)) w) ν := h₂.symm ▸ hil
    have h₄ := sq_mean (f:=q) (g:=S.indicator (fun _ => (1:ℝ))) hi h₁ h₃
    rw [show (∫ w, q w*S.indicator (fun _ => (1:ℝ)) w ∂ν) =
      ∫ w, S.indicator q w ∂ν by rw [h₂]] at h₄
    have h₅ : (∫ w, S.indicator (fun _ => (1:ℝ)) w ^2 ∂ν) = ν.real S := by
      rw [he,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
    rw [h₅] at h₄
    have hu : 0 ≤ Stage.avg P.x := div_nonneg (Finset.sum_nonneg fun i _ => hx i) (Nat.cast_nonneg _)
    exact le_of_sq_le_sq (h₄.trans ((mul_le_mul_of_nonneg_right (hm.trans
      (mul_le_mul_of_nonneg_right (by nlinarith) hc)) measureReal_nonneg).trans hf)) hy
  obtain ⟨hi,hm⟩ := h.mean P.U (P.weights 0)
  have hi' : Integrable P.atSource ν := hi
  have hm' : (∫ w, P.atSource w ∂ν) = P.target := hm
  have ha' : Integrable a ν := (hi'.const_mul _).add (integrable_const _)
  have hu : 0 < P.target := P.Dpos
  have hb (w) : d w ≤ a w + S.indicator q w := by
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw]
      have hv : 0 ≤ P.atSource w := nonneg_loss ha _ _
      exact (hd.outside w hw).trans (le_add_of_nonneg_left (by unfold a;positivity))
    rw [Set.indicator_of_notMem hw,add_zero]
    exact hd.inside w hw
  have hj : Integrable d ν := (ha'.add hil).mono' hd.measurable.aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (hd.nonneg w)];exact hb w)
  refine ⟨hj,(integral_mono hj (ha'.add hil) hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add ha' hil]
  refine add_le_add ?_ hfb
  unfold a
  rw [integral_add (hi'.const_mul _) (integrable_const _),integral_const_mul,hm',
    integral_const,probReal_univ,one_smul]
  nlinarith

theorem additive_expected (h : Isotropic ν C) (hc : 3 ≤ C) (hn : 0 < (n:ℝ))
    (he : 0 < P.e) (hx : ∀ i, 0 ≤ P.x i) (ha : ∀ i, 0 ≤ P.weights 0 i)
    (ht : Stage.avg P.x ≤ 2) (ht' : P.target ≤ 2)
    (hf : ν.real (P.fails u Z) ≤ Real.exp (-(2*Real.log n)))
    {d : Vec n → ℝ} (hd : Effective P Z n u d) :
    Integrable d ν ∧ (∫ w, d w ∂ν) ≤ (1+3*P.e)*P.target + 5*C/n := by
  have hp : 0 < C := by linarith
  refine h.expected hp.le he hx ha ht (by positivity) ?_ hd
  refine (mul_le_mul_of_nonneg_left (cutoff_iso P h hc hn ha ht' Z hf) (by positivity)).trans ?_
  field_simp; nlinarith [sq_nonneg C]

theorem exact_expected (hL : 0 < P.L) (hn : 0 < (n:ℝ)) (hm : 1 ≤ (n:ℝ)*P.L)
    (he : 0 < P.e) (hx : ∀ i, 0 ≤ P.x i) (ha : ∀ i, 0 ≤ P.weights 0 i)
    (ht : Stage.avg P.x ≤ 2)
    (hf : (law n).real (P.fails u Z) ≤ Real.exp (-(20*n*P.L)))
    {d : Vec n → ℝ} (hd : Effective P Z (40*n*P.L*P.target) u d) :
    Integrable d (law n) ∧ (∫ w, d w ∂law n) ≤
      (1+3*P.e)*P.target + 6*Real.exp (-(5*n*P.L)) := by
  refine (gaussian_iso n).expected (by norm_num) he hx ha ht (by positivity) ?_ hd
  refine (mul_le_mul_of_nonneg_left (cutoff_gaussian P hL hn hm ha Z hf) (by norm_num)).trans_eq ?_
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,show -(5*n*P.L)+ -(5*n*P.L) = -(10*n*P.L) by ring]
  ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian

/-! ## Winner -/

open MeasureTheory ProbabilityTheory Real Filter Set
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode
open Stage.Pivot
variable {n B t M : ℕ} {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]

def scores (ok : Fin M → Set Ω) (cost : Fin M → Ω → ℝ) (w : Ω) : Block.Row M := by
  classical
  exact fun i _ => if w ∈ ok i then 1/(1+cost i w) else 0

variable [NeZero M]
def choose (ok : Fin M → Set Ω) (cost : Fin M → Ω → ℝ) (w : Ω) :=
  Block.pick (scores ok cost w)

theorem choose_measurable {ok : Fin M → Set Ω} {cost : Fin M → Ω → ℝ}
    (ho : ∀ i, MeasurableSet (ok i)) (hc : ∀ i, Measurable (cost i)) :
    Measurable (choose ok cost) := by
  classical
  apply Block.pick_measurable.comp
  refine Measurable.of_eval fun i => Measurable.of_eval fun _ => ?_
  exact Measurable.ite (ho i) (measurable_const.div (measurable_const.add (hc i))) measurable_const

omit [MeasurableSpace Ω] in
theorem chosen {ok : Fin M → Set Ω} {cost : Fin M → Ω → ℝ}
    (w : Ω) (hh : ∀ i, 0 ≤ cost i w) (j : Fin M) (hj : w ∈ ok j) :
    w ∈ ok (choose ok cost w) ∧ cost (choose ok cost w) w ≤ cost j w := by
  classical
  let i := choose ok cost w
  have h : scores ok cost w j 0 ≤ scores ok cost w i 0 := (Block.first_max _).choose_spec.1 j
  simp only [scores,ite_eq_left hj] at h
  have hp (r : Fin M) : 0 < 1+cost r w := by linarith [hh r]
  by_cases hi : w ∈ ok i
  · rw [ite_eq_left hi,div_le_div_iff₀ (hp _) (hp _),one_mul,one_mul] at h
    exact ⟨hi,le_of_add_le_add_left h⟩
  rw [ite_eq_right hi] at h
  exact False.elim ((one_div_pos.mpr (hp _)).not_ge h)

omit [NeZero M] in
theorem at_index {j : Ω → Fin M} {g : Fin M → Ω → X}
    (hj : Measurable j) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun w => g (j w) w) := by
  have h : Measurable (fun p : Fin M × Ω => g p.1 p.2) :=
    measurable_from_prod_countable_right hg
  exact h.comp (hj.prodMk measurable_id)

namespace Plan
variable (P : Plan n)

theorem run_measurable (t : ℕ) (Z : Fin t → Row n B) :
    Measurable (fun s => P.run t s Z) := by
  induction t with
  | zero => exact measurable_id.prodMk measurable_const
  | succ t ih =>
    have ha : Measurable (fun s : State n => (s,Z 0)) := measurable_id.prodMk measurable_const
    have hv := (joint (g:=P.emit) (B:=B) P.emit_measurable).comp ha
    have hy := (ih (fun j => Z j.succ)).comp ((P.machine B).update.comp ha)
    have h : Measurable (fun p : Token B × (Fin t → Token B) => Fin.cons (α:=fun _ : Fin (t+1) => Token B) p.1 p.2) :=
      measurable_of_countable _
    exact hy.fst.prodMk (h.comp (hv.prodMk hy.snd))

theorem residual_measurable (Z : Fin t → Row n B) :
    Measurable (P.residual Z) :=
  ((P.run_measurable t Z).comp P.start_measurable).fst.snd

variable (Z : Fin M → Fin t → Row n B) (u : ℝ)

def firstChoice := choose (fun j => (P.fails u (Z j))ᶜ)
  (fun j w => Stage.energy (P.weights P.length) (P.residual (Z j) w))

theorem first_measurable : Measurable (P.firstChoice Z u) := by
  apply choose_measurable (fun i => (P.fail_measurable u (Z i)).compl)
  intro i
  have h := P.residual_measurable (Z i)
  unfold Stage.energy Stage.avg
  fun_prop

theorem first_valid (ha : ∀ i, 0 ≤ P.weights P.length i) (w : Vec n)
    (j : Fin M) (hj : w ∉ P.fails u (Z j)) :
    w ∉ P.fails u (Z (P.firstChoice Z u w)) := by
  refine (chosen (ok:=fun i => (P.fails u (Z i))ᶜ)
    (cost:=fun i w => Stage.energy (P.weights P.length) (P.residual (Z i) w)) w
    (fun i => ?_) j hj).1
  exact div_nonneg (Finset.sum_nonneg fun r _ => mul_nonneg (ha r) (sq_nonneg _))
    (Nat.cast_nonneg _)

end Plan
end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Gaussian.Encode

/-! ## BackMeasurable -/

open MeasureTheory Real Matrix
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot
variable {k : ℕ}

theorem back_measurable (U : Mat k) (δ : Vec k) (i : Fin k) :
    Measurable (fun w => back U w δ i) := by
  have h (N : ℕ) : ∀ j : Fin k, k-j.val ≤ N → Measurable (fun w => back U w δ j) := by
    induction N with
    | zero => intro j hj;omega
    | succ N ih =>
      intro j hj
      have hm (q : Fin k) : Measurable (fun w => if j < q then
          U j q * ((back U w δ q:ℝ)*δ q) else 0) := by
        by_cases hq : j < q
        · simp only [ite_eq_left hq]
          have hv := ih q (by omega)
          fun_prop
        simp only [ite_eq_right hq];exact measurable_const
      have hs := Finset.measurable_fun_sum Finset.univ (fun q _ => hm q)
      conv => arg 1; ext w; rw [back,round_eq]
      fun_prop
  exact h k i (Nat.sub_le _ _)

theorem Solver.measurable {n e D b : ℝ} {G : Mat k} {a : Vec k}
    (S : Solver a n e D b G) : Measurable S.m := by
  have h : Measurable (fun y => S.L⁻¹ *ᵥ y) := by
    unfold Matrix.mulVec dotProduct;fun_prop
  exact Measurable.of_eval fun i => (back_measurable _ _ i).comp h

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Stage.Pivot
