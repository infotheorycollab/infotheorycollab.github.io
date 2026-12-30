module
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Regular
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Concentrated Lee columns and exchangeable rounding of the SDP covariance. -/
@[expose] public section
noncomputable section

/-! ## Concentration -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Ach
open Finset
open scoped Classical

open Real
variable {ι κ β : Type} [Fintype ι] [Fintype κ] [Fintype β]
def avg (f : ι → ℝ) := (∑ i, f i)/(Fintype.card ι:ℝ)
theorem avg_const [Nonempty ι] (c : ℝ) : avg (fun _ : ι => c) = c := by
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  have h : (0:ℝ) < Fintype.card ι := by positivity
  field_simp

theorem avg_mul (f : ι → ℝ) (c : ℝ) : avg (fun i => f i * c) = avg f * c := by
  unfold avg;rw [← sum_mul];ring
theorem mul_avg (f : ι → ℝ) (c : ℝ) : avg (fun i => c * f i) = c * avg f := by
  unfold avg;rw [← mul_sum];ring
theorem avg_mul_card (f : ι → ℝ) [Nonempty ι] :
    avg f * Fintype.card ι = ∑ i, f i := div_mul_cancel₀ _ (by positivity)
theorem avg_prod (f : ι × κ → ℝ) :
    avg f = avg (fun i => avg fun j => f (i,j)) := by
  simp only [avg,Fintype.sum_prod_type,div_eq_mul_inv,← sum_mul,Fintype.card_prod,Nat.cast_mul,
    mul_inv_rev]; ring
theorem sum_avg (f : ι → κ → ℝ) :
    (∑ i, avg (f i)) = avg (fun k => ∑ i, f i k) := by
  unfold avg;rw [sum_comm]; simp only [div_eq_mul_inv,← sum_mul]

theorem avg_add (f g : ι → ℝ) : avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg,sum_add_distrib,add_div]

theorem avg_sub (f g : ι → ℝ) : avg (fun i => f i - g i) = avg f - avg g := by
  simp only [avg,sum_sub_distrib,sub_div]

theorem avg_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem avg_le [Nonempty ι] {f : ι → ℝ} {x : ℝ} (h : ∀ i, f i ≤ x) : avg f ≤ x :=
  (avg_mono h).trans_eq (avg_const _)

theorem le_avg [Nonempty ι] {f : ι → ℝ} {x : ℝ} (h : ∀ i, x ≤ f i) : x ≤ avg f :=
  (avg_const _).symm.trans_le (avg_mono h)

theorem avg_abs [Nonempty ι] {f : ι → ℝ} {x : ℝ} (h : ∀ i, |f i| ≤ x) : |avg f| ≤ x :=
  abs_le.mpr ⟨le_avg fun i => (abs_le.mp (h i)).1,avg_le fun i => (abs_le.mp (h i)).2⟩

theorem avg_independent (f : ι → β → ℝ) :
    avg (fun x : ι → β => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  simp only [avg,prod_div_distrib,Fintype.prod_sum,Fintype.card_fun,prod_const,card_univ,
    Nat.cast_pow]

variable [Nonempty β]

theorem mgf (f : β → ℝ) (hf : ∀ x, |f x| ≤ 1) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    avg (fun x => exp (a*f x)) ≤ exp (a*avg f+a^2) := by
  have h (x : β) : exp (a*f x) ≤ 1+a*f x+a^2 := by
    have ht : |a*f x| ≤ a := by rw [abs_mul,abs_of_nonneg ha]; exact mul_le_of_le_one_right ha (hf x)
    have he := (abs_le.mp (abs_exp_sub_one_sub_id_le (ht.trans ha'))).2
    linarith [sq_le_sq.mpr (show |a*f x| ≤ |a| by rwa [abs_of_nonneg ha])]
  apply le_trans (avg_mono h)
  rw [avg_add,avg_add,avg_const,avg_const,mul_avg]
  linarith [add_one_le_exp (a*avg f+a^2)]

theorem mgf_sum (f : ι → β → ℝ) (hf : ∀ i x, |f i x| ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    avg (fun x : ι → β => exp (a * ∑ i, f i (x i))) ≤
      exp (a * (∑ i, avg (f i)) + Fintype.card ι * a^2) := by
  simp only [mul_sum,exp_sum]
  rw [avg_independent (fun i (x : β) => exp (a*f i x))]
  apply le_trans (prod_le_prod₀ (fun i _ => le_avg fun _ => (exp_pos _).le)
    (fun i _ => mgf (f i) (hf i) ha ha'))
  rw [← exp_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]

theorem select (f : κ → ι → β → ℝ) (hf : ∀ j i x, |f j i x| ≤ 1)
    {e : ℝ} (he : 0 ≤ e)
    (h : 4*(Fintype.card ι:ℝ)*log (Fintype.card κ+1) ≤ e^2) :
    ∃ x : ι → β, ∀ j, (∑ i, f j i (x i)) ≤ (∑ i, avg (f j i))+e := by
  let n := (Fintype.card ι:ℝ)
  let m := (Fintype.card κ:ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hm : 0 < m+1 := by unfold m; positivity
  by_cases hb : 2*n ≤ e
  · refine ⟨Classical.arbitrary _,fun j => ?_⟩
    have l (i : ι) : -1 ≤ avg (f j i) := le_avg fun x => (abs_le.mp (hf j i x)).1
    have u (i : ι) : f j i ((Classical.arbitrary (ι → β)) i) ≤ 1 :=
      (abs_le.mp (hf j i _)).2
    have h1 := sum_le_sum (s := univ) (fun i _ => l i)
    have h2 := sum_le_sum (s := univ) (fun i _ => u i)
    simp only [sum_const,card_univ,nsmul_eq_mul] at h1 h2
    unfold n at hb
    linarith
  have hn' : 0 < n := by linarith
  let a := e/(2*n)
  have ha : 0 ≤ a := by unfold a;positivity
  have ha' : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hc : n*a^2+log (m+1) ≤ a*e := by
    change 4*n*log (m+1) ≤ e^2 at h
    unfold a;field_simp;linarith
  let g (j : κ) (x : ι → β) :=
    exp (a*(∑ i, f j i (x i))-a*((∑ i, avg (f j i))+e))
  have hg (j : κ) : avg (g j) ≤ 1/(m+1) := by
    have h' := mgf_sum (f j) (hf j) ha ha'
    unfold g
    simp only [exp_sub,div_eq_mul_inv,avg_mul]
    apply le_trans (mul_le_mul_of_nonneg_right h' (by positivity))
    rw [← exp_neg,← exp_add,one_mul,← exp_log hm,← exp_neg]
    apply exp_le_exp.mpr
    unfold n at hc
    linarith
  have hv := sum_le_sum (s := univ) (fun j _ => hg j)
  rw [sum_avg,sum_const,card_univ,nsmul_eq_mul] at hv
  by_contra! hx
  have hu : 1 ≤ avg (fun x => ∑ j, g j x) := by
    apply le_avg
    intro x
    obtain ⟨j,hj⟩ := hx x
    apply le_trans _ (single_le_sum (f := fun j => g j x) (fun j _ => (exp_pos _).le)
      (mem_univ j))
    apply one_le_exp_iff.mpr
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hj.le ha)
  have hh : m * (1/(m+1)) < 1 := by rw [← mul_div_assoc,div_lt_iff₀ hm];linarith
  exact hh.not_ge (hu.trans hv)

end InfoTheory.PaperProofs.LeeWeightFCLC.Ach

/-! ## Rows -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Ach
open Finset
open scoped Classical

variable {q n m r : ℕ} [NeZero q]

def rho (x y : ZMod q) := 1 - (lee (x-y):ℝ)/delta q
def factor (q : ℕ) := (2:ℝ)*half q/delta q

omit [NeZero q] in
theorem rho_self (x : ZMod q) : rho x x = 1 := by simp [rho,lee]

theorem rho_symm (x y : ZMod q) : rho x y = rho y x := by rw [rho,rho,lee_symm]

omit [NeZero q] in
theorem half_le (hq : 2 ≤ q) : (half q:ℝ) ≤ 2*delta q ∧ delta q ≤ half q := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hh : (2:ℝ)*half q ≤ q := by exact_mod_cast (show 2*half q ≤ q by unfold half;omega)
  have hy : (half q:ℝ)/q ≤ 1/2 := by field_simp;linarith
  unfold delta
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (half q),
    show (0:ℝ) ≤ half q/q by positivity]

omit [NeZero q] in
theorem factor_bounds (hq : 2 ≤ q) : 2 ≤ factor q ∧ factor q ≤ 4 := by
  rw [factor,le_div_iff₀ (delta_pos hq),div_le_iff₀ (delta_pos hq)]
  constructor <;> linarith [half_le hq]

omit [NeZero q] in
theorem rho_abs (hq : 2 ≤ q) (x y : ZMod q) : |rho x y| ≤ 1 := by
  have hp := delta_pos hq
  have h : (lee (x-y):ℝ)/delta q ≤ 2 := (div_le_iff₀ hp).mpr
    ((Nat.cast_le.mpr (lee_bound _)).trans (half_le hq).1)
  unfold rho
  rw [abs_le]
  constructor <;> linarith [show (0:ℝ) ≤ lee (x-y)/delta q by positivity]

omit [NeZero q] in
theorem rho_shift (x y u : ZMod q) : rho (x+u) (y+u) = rho x y := by simp [rho]

theorem sum_rho (hq : 2 ≤ q) (y : ZMod q) : (∑ x, rho x y) = 0 := by
  have hp := delta_pos hq
  have hx : ∑ x : ZMod q, (lee (x-y):ℝ) = q*delta q :=
    (Equiv.sum_comp (Equiv.subRight y) (fun x => (lee x:ℝ))).trans (lee_sum q)
  simp only [rho,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,
    ← sum_div,hx,mul_div_cancel_right₀ _ hp.ne',sub_self]

theorem avg_rho (hq : 2 ≤ q) (x y : ZMod q) : avg (fun u => rho (x+u) y) = 0 := by
  have he := Equiv.sum_comp (Equiv.addLeft x) (fun z => rho z y)
  unfold avg
  rw [show (∑ u, rho (x+u) y) = 0 from he.trans (sum_rho hq y),zero_div]

def Row (q n r : ℕ) (k : ℤ) (v : Fin n → ZMod q) [NeZero q] :=
  ∀ f : ZMod q → ℝ, ∑ i, f (v i) = r * ∑ x, f x + (k:ℝ)*(f 0-f ↑(half q))

theorem replaced (u v : ZMod q) (l : ℕ) (hl : l ≤ r) (hn : n = r*q) :
    ∃ z : Fin n → ZMod q, ∀ f : ZMod q → ℝ,
      ∑ i, f (z i) = r * ∑ x, f x + (l:ℝ)*(f u-f v) := by
  let I := Fin l ⊕ Fin (r-l)
  let e : Fin n ≃ I × ZMod q := Fintype.equivOfCardEq (by
    simp [I,Nat.add_sub_of_le hl,hn])
  let p (i : I × ZMod q) := Sum.elim (fun _ => if i.2=v then u else i.2) (fun _ => i.2) i.1
  refine ⟨p ∘ e,fun f => ?_⟩
  have hx (x : ZMod q) : f (if x=v then u else x) = f x + (if x=v then f u-f v else 0) := by
    split <;> simp_all
  rw [show (∑ i, f ((p ∘ e) i)) = ∑ i, f (p i) from Equiv.sum_comp e (fun i => f (p i))]
  simp only [I,Fintype.sum_prod_type,Fintype.sum_sum_type,p,Sum.elim_inl,Sum.elim_inr,hx,
    sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub hl]
  ring

theorem row_exists {k : ℤ} (hk : |k| ≤ (r:ℤ)) (hn : n=r*q) :
    ∃ v : Fin n → ZMod q, Row q n r k v := by
  have hl : k.natAbs ≤ r := by rw [← Int.ofNat_le,Int.natCast_natAbs];exact hk
  have hc : (k.natAbs:ℝ) = |(k:ℝ)| := by simp
  rcases le_total 0 k with h|h
  · obtain ⟨z,hz⟩ := replaced (0:ZMod q) (half q) _ hl hn
    refine ⟨z,fun f => ?_⟩
    rw [hz,show (k.natAbs:ℝ)=(k:ℝ) from hc.trans (abs_of_nonneg (by exact_mod_cast h))]
  · obtain ⟨z,hz⟩ := replaced (↑(half q):ZMod q) 0 _ hl hn
    refine ⟨z,fun f => ?_⟩
    have he : (k.natAbs:ℝ)=-(k:ℝ) := hc.trans (abs_of_nonpos (by exact_mod_cast h))
    rw [hz,he];ring

theorem row_score (hq : 2 ≤ q) {k l : ℤ} {v u : Fin n → ZMod q}
    (hv : Row q n r k v) (hu : Row q n r l u) :
    (∑ i, ∑ j, rho (v i) (u j)) = (k:ℝ)*l*factor q := by
  have hh : lee ((↑(half q):ZMod q)-0) = half q := by
    simpa [gap] using lee_nat (q := q) (x := half q) (y := 0) le_rfl (by omega)
  have ht (x : ZMod q) : ∑ i, rho (v i) x = (k:ℝ)*(rho 0 x-rho (half q) x) := by
    rw [hv (fun t => rho t x),sum_rho hq];ring
  have hs (x : ZMod q) : ∑ i, rho x (u i) = (l:ℝ)*(rho 0 x-rho (half q) x) := by
    simp_rw [rho_symm x]
    rw [hu (fun t => rho t x),sum_rho hq];ring
  rw [sum_comm]
  simp only [ht,← mul_sum,sum_sub_distrib,hs,rho_self]
  rw [rho_symm 0]
  simp only [rho,factor,hh]
  ring

abbrev Perms (m n : ℕ) := Fin m → Equiv.Perm (Fin n)
theorem row_mean {v : Fin m → Fin n → ℝ} {s : Fin m → ℝ} (hn : 1 < n)
    (hs : ∀ i, ∑ x, v i x = s i) (i : Fin m) (x : Fin n) :
    avg (fun p : Perms m n => v i (p i x)) = s i/n := by
  let f (y : Fin n) (p : Perms m n) := v i (p i y)
  have he (y : Fin n) : avg (f y) = avg (f x) := by
    let e : Perms m n := fun _ => Equiv.swap x y
    unfold avg
    congr 1
    simpa [f,e,Equiv.coe_mulRight] using Equiv.sum_comp (Equiv.mulRight e) (f x)
  have hh := sum_avg f
  have he' (p : Perms m n) : ∑ y, f y p = s i := (Equiv.sum_comp (p i) (v i)).trans (hs i)
  simp only [he,he',avg_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  rw [eq_div_iff (by exact_mod_cast (show n ≠ 0 by omega)),mul_comm]
  exact hh


def corr (v : Fin m → Fin n → ZMod q) (i j : Fin m) (x y : Fin n) :=
  avg fun p : Perms m n => rho (v i (p i x)) (v j (p j y))

omit [NeZero q] in
theorem exchange (v : Fin m → Fin n → ZMod q) (hn : 1 < n)
    (i j : Fin m) (x y : Fin n) (hd : i=j → x ≠ y) :
    n * corr v i j x y =
      let S := ∑ t, ∑ z, rho (v i t) (v j z)
      if i=j then (S-n)/(n-1:ℝ) else S/n := by
  let f (z : Fin n) (p : Perms m n) := rho (v i (p i x)) (v j (p j z))
  have he (z : Fin n) (hz : i=j → x ≠ z) : avg (f z) = avg (f y) := by
    let e : Perms m n := fun k => if k=j then Equiv.swap y z else 1
    have hi : e i x = x := by
      by_cases h : i=j
      · simp only [e,ite_eq_left h,Equiv.swap_apply_of_ne_of_ne (hd h) (hz h)]
      · simp [e,h]
    have hj : e j y = z := by simp [e]
    unfold avg
    congr 1
    simpa only [f,Equiv.coe_mulRight,Pi.mul_apply,Equiv.Perm.mul_apply,hi,hj] using
      Equiv.sum_comp (Equiv.mulRight e) (f y)
  have hh := sum_avg f

  let V (a : Fin m) (t : Fin n) := ∑ z, rho (v a t) (v j z)
  have he' (p : Perms m n) : ∑ z, f z p = V i (p i x) :=
    Equiv.sum_comp (p j) (fun t => rho (v i (p i x)) (v j t))
  have hg := row_mean (v := V) (s := fun a => ∑ t, V a t) hn (fun _ => rfl) i x
  simp only [he',hg] at hh
  change n * avg (f y) = _
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  dsimp only
  split
  · rename_i hij
    have hf (z : Fin n) : avg (f z) = (if x=z then 1-avg (f y) else 0) + avg (f y) := by
      split
      · subst z
        have hforall : f x = fun _ => 1 := by
          funext p;unfold f;rw [hij,rho_self]
        rw [hforall,avg_const];ring
      · rw [zero_add];exact he z (fun _ => ‹_›)
    rw [sum_congr rfl (fun z _ => hf z)] at hh
    simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hh
    rw [eq_div_iff (by linarith)]
    field_simp at hh
    unfold V at hh
    linarith
  · rename_i hij
    simp only [fun z => he z (fun h => (hij h).elim),sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul] at hh
    exact hh

end InfoTheory.PaperProofs.LeeWeightFCLC.Ach

/-! ## Design -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Ach
open Finset
open scoped Classical

open Matrix Filter
open scoped Topology MatrixOrder
variable {m n N q r : ℕ} {d : ℝ}

def lag (a : ℝ) (i j : Fin m) := a*((i.val:ℝ)-j.val)

structure Design (q m n : ℕ) (a d g : ℝ) where
  v : Fin m → Fin m → Fin n → ZMod q
  hn : 1 < n
  bound : ∀ (i j : Fin m) (x y : Fin n), (i=j → x ≠ y) →
    (g*n)*avg (fun k => corr (v k) i j x y) <
      2*max a |lag a i j| - d + a

/- A single square-root row with a uniform row index realizes C exactly.
The remaining estimates control rounding uniformly as the alphabet varies. -/
theorem realize (hN : 10 ≤ N) {C : Matrix (Fin (N^2)) (Fin (N^2)) ℝ} (hc : C.PosSemidef) :
    ∃ X : Fin (N^2) → Fin (N^2) → ℝ, ∀ i j, avg (fun k => X k i * X k j) = C i j := by
  obtain ⟨B,hb,_,he⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hc.isHermitian
      (QuasispectrumRestricts.nnreal_of_nonneg hc.nonneg)
  have h' : Bᴴ * B = C := by rw [← Matrix.star_eq_conjTranspose,hb.star_eq,he]
  refine ⟨fun k i => N * B k i,fun i j => ?_⟩
  rw [← h',Matrix.mul_apply,avg,Fintype.card_fin,Nat.cast_pow]
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [div_eq_iff (by positivity),sum_mul]
  apply sum_congr rfl
  intro k _
  rw [Matrix.conjTranspose_apply,star_trivial]
  ring

theorem tendsto_avg {ι : Type} [Fintype ι] {f : ℕ → ι → ℝ} {g : ι → ℝ}
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n => avg (f n)) atTop (𝓝 (avg g)) :=
  (tendsto_finsetSum _ fun i _ => h i).div_const _


def amp (q n : ℕ) := Real.sqrt (n/factor q)
def chop (q n : ℕ) (x : ℝ) := ⌊amp q n * x⌋
def coeff (q n : ℕ) (x y D : ℝ) :=
  ((chop q n x:ℝ)*chop q n y*factor q-n*D)/(n-D:ℝ)

theorem amp_pos (hq : 2 ≤ q) (hn : 0 < n) : 0 < amp q n := by
  have h : 0 < factor q := lt_of_lt_of_le (by norm_num) (factor_bounds hq).1
  unfold amp; positivity

variable {Q R L : ℕ → ℕ} {g : ℕ → ℝ}

theorem amp_limit (hq : ∀ᶠ t in atTop, 2 ≤ Q t)
    (hn : Tendsto (fun t => (L t:ℝ)) atTop atTop) :
    Tendsto (fun t => amp (Q t) (L t)) atTop atTop := by
  apply Real.tendsto_sqrt_atTop.comp
  apply tendsto_atTop_mono' atTop _ (hn.atTop_div_const (by norm_num : (0:ℝ)<4))
  filter_upwards [hq] with t ht
  exact div_le_div_of_nonneg_left (by positivity)
    (lt_of_lt_of_le (by norm_num) (factor_bounds ht).1) (factor_bounds ht).2

theorem chop_limit (hq : ∀ᶠ t in atTop, 2 ≤ Q t)
    (hn : Tendsto (fun t => (L t:ℝ)) atTop atTop) (x : ℝ) :
    Tendsto (fun t => (chop (Q t) (L t) x:ℝ)/amp (Q t) (L t)) atTop (𝓝 x) := by
  have ht := amp_limit hq hn
  have hi : Tendsto (fun t => (1:ℝ)/amp (Q t) (L t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun t => x-1/amp (Q t) (L t)) atTop (𝓝 x) by simpa using hi.const_sub x)
    tendsto_const_nhds
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with t hp
    unfold chop
    rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith [Int.lt_floor_add_one (amp (Q t) (L t)*x)]
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with t hp
    unfold chop
    rw [div_le_iff₀ hp]
    linarith [Int.floor_le (amp (Q t) (L t)*x)]

theorem chop_bound (hq : ∀ᶠ t in atTop, 2 ≤ Q t)
    (hn : Tendsto (fun t => (L t:ℝ)) atTop atTop)
    (hr : Tendsto (fun t => (R t:ℝ)/Q t) atTop atTop)
    (he : ∀ᶠ t in atTop, L t = R t*Q t) (x : ℝ) :
    ∀ᶠ t in atTop, |chop (Q t) (L t) x| ≤ (R t:ℤ) := by
  have ht := (chop_limit hq hn x).abs
  let b := |x|+1
  have hb : 0 < b := by unfold b;positivity
  filter_upwards [hq,he,hn.eventually (eventually_gt_atTop 0),hr.eventually (eventually_ge_atTop (b^2)),
    ht.eventually (gt_mem_nhds (show |x| < b by unfold b;linarith))] with t hq he hn hr ht
  have hp : (0:ℝ) < Q t := by exact_mod_cast (show 0 < Q t by omega)
  have hf : 1 ≤ factor (Q t) := le_trans (by norm_num) (factor_bounds hq).1
  have ha := amp_pos hq (Nat.cast_pos.mp hn)
  rw [abs_div,abs_of_pos ha,(div_lt_iff₀ ha)] at ht
  apply Int.cast_le (R := ℝ) |>.mp
  rw [Int.cast_abs,Int.cast_natCast]
  apply ht.le.trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,amp,Real.sq_sqrt (div_nonneg hn.le (by linarith))]
  have h1 := div_le_self hn.le hf
  apply le_trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg b))
  rw [he,Nat.cast_mul]
  have h2 := (le_div_iff₀ hp).mp hr
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (R t))]

theorem coeff_limit (hq : ∀ᶠ t in atTop, 2 ≤ Q t)
    (hn : Tendsto (fun t => (L t:ℝ)) atTop atTop) (x y D : ℝ) :
    Tendsto (fun t => coeff (Q t) (L t) x y D) atTop (𝓝 (x*y-D)) := by
  have hz : Tendsto (fun t => D/(L t:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have h := (((chop_limit hq hn x).mul (chop_limit hq hn y)).sub_const D).div
    (hz.const_sub 1) (by norm_num)
  rw [sub_zero,div_one] at h
  refine h.congr' ?_
  filter_upwards [hq,hn.eventually (eventually_gt_atTop 0)] with t hq hn
  have hf : 0 < factor (Q t) := lt_of_lt_of_le (by norm_num) (factor_bounds hq).1
  dsimp only [coeff,Pi.div_apply]
  rw [div_mul_div_comm,← sq,amp, Real.sq_sqrt (div_nonneg hn.le hf.le)]
  field_simp

theorem design (hN : 10 ≤ N) (hd : SDP N d) (hq : ∀ᶠ t in atTop, 2 ≤ Q t)
    (hn : Tendsto (fun t => (L t:ℝ)) atTop atTop)
    (hr : Tendsto (fun t => (R t:ℝ)/Q t) atTop atTop)
    (he : ∀ᶠ t in atTop, L t = R t*Q t)
    (hg : Tendsto g atTop (𝓝 (4/(1/N:ℝ)))) :
    ∀ᶠ t in atTop, Nonempty (Design (Q t) (N^2) (L t) (1/N) d (g t)) := by
  obtain ⟨_,C,hC,hu⟩ := sdp_iff.mp hd
  obtain ⟨X,hX⟩ := realize hN hC
  have hp : 0 < N^2 := by have : 0 < N := (by omega); positivity
  let : NeZero (N^2) := ⟨hp.ne'⟩
  let a := (1:ℝ)/N
  have ha : 0 < a := by have hn : 0 < N := (by omega); unfold a; positivity
  let δ (i j : Fin (N^2)) : ℝ := if i=j then 1 else 0
  let W (t : ℕ) (i j : Fin (N^2)) :=
    avg fun k => coeff (Q t) (L t) (X k i) (X k j) (δ i j)
  have hB (i j : Fin (N^2)) : ∀ᶠ t in atTop,
      g t * W t i j < 2*max a |lag a i j| - d+a := by
    have hh : Tendsto (fun t => W t i j) atTop (𝓝 (C i j-δ i j)) := by
      rw [← hX,← avg_const (ι := Fin (N^2)) (δ i j),← avg_sub]
      exact tendsto_avg (fun k => coeff_limit hq hn _ _ _)
    apply (hg.mul hh).eventually (gt_mem_nhds _)
    have hh : C i j ≤ δ i j + a*(2*max a |lag a i j| - d)/4 := by
      apply (hu i j).trans
      unfold envelope δ lag
      simp only [← Fin.ext_iff,abs_mul,abs_of_pos ha]
      split <;> next h =>
        have := le_max_left a (a*|(i.val:ℝ)-j.val|)
        have := le_max_right a (a*|(i.val:ℝ)-j.val|)
        unfold a at *
        nlinarith
    change 4/a*(C i j-δ i j) < _
    rw [div_mul_eq_mul_div,div_lt_iff₀ ha]
    nlinarith
  have hU (k i : Fin (N^2)) := chop_bound hq hn hr he (X k i)
  filter_upwards [eventually_all.mpr (fun k => eventually_all.mpr (hU k)),
    eventually_all.mpr (fun i => eventually_all.mpr (hB i)),hq,he,
    hn.eventually (eventually_gt_atTop 1)] with t hU hV hq he hl
  let : NeZero (Q t) := ⟨by omega⟩
  choose v hv using fun k i => row_exists (hU k i) he
  have hn : 1 < L t := by exact_mod_cast hl
  refine ⟨v,hn,?_⟩
  intro i j x y h
  have hE (k : Fin (N^2)) :
      (L t:ℝ)*corr (v k) i j x y = coeff (Q t) (L t) (X k i) (X k j) (δ i j) := by
    rw [exchange _ hn i j x y h]
    simp only [row_score hq (hv k i) (hv k j),coeff,δ]
    split <;> simp
  have hh := hV i j
  unfold W at hh
  simp_rw [← hE,mul_avg] at hh
  rw [mul_assoc]
  exact hh

end InfoTheory.PaperProofs.LeeWeightFCLC.Ach

/-! ## Offsets -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Ach
open Finset
open scoped Classical

variable {q m n H : ℕ} [NeZero q] {a g d : ℝ}

def idx {q : ℕ} (h : 0 < q) (i : ℕ) : Fin q := ⟨i%q,Nat.mod_lt _ h⟩
omit [NeZero q] in
theorem idx_ne {i j : ℕ} (h : 0 < q) (hi : i < j) (hj : j < i+q) :
    idx h i ≠ idx h j := by
  intro he
  have hh : i%q = j%q := congrArg Fin.val he
  have h1 := Nat.mod_add_div i q
  have h2 := Nat.mod_add_div j q
  by_cases hl : j/q ≤ i/q
  · have := Nat.mul_le_mul_left q hl; omega
  · have := Nat.mul_le_mul_left q (show i/q+1 ≤ j/q by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
def block (m n b : ℕ) (o : Fin m) := (b/n+o.val)/m
def cell (hm : 0 < m) (n b : ℕ) (o : Fin m) := idx hm (b/n+o.val)

theorem shifted (hm : 0 < m) (b h : ℕ) (z : ℝ) :
    avg (fun o : Fin m => if (idx hm (b+o.val)).val+h < m then z else 0) =
      ((m-h:ℕ)*z)/(m:ℝ) := by
  let f (o : Fin m) := idx hm (b+o.val)
  have hi : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i.val j.val with hl|hl|hl
    · exact (idx_ne (i := b+i.val) (j := b+j.val) hm (by omega) (by omega) he).elim
    · exact Fin.ext hl
    · exact (idx_ne (i := b+j.val) (j := b+i.val) hm (by omega) (by omega) he.symm).elim
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  unfold avg
  change (∑ i, if (e i).val+h<m then z else 0) / (Fintype.card (Fin m):ℝ) = _
  rw [e.sum_comp (fun i => if i.val+h<m then z else 0),Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => if i+h<m then z else 0)]
  have he : (range m).filter (fun j => j+h<m) = range (m-h) := by
    ext j;simp only [mem_filter,mem_range];omega
  rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul]

theorem block_cases (hm : 0 < m) (hH : 0 < H) (b c h : ℕ)
    (hc : c/n=b/n+h) (hh : h+m ≤ H*m) (o : Fin m) :
    (block m n b o = block m n c o ∧ (cell hm n c o).val=(cell hm n b o).val+h ∧
      (cell hm n b o).val+h < m) ∨
    (idx hH (block m n b o) ≠ idx hH (block m n c o) ∧ m ≤ (cell hm n b o).val+h) := by
  unfold block cell idx
  simp only [hc]
  have h1 := Nat.mod_add_div (b/n+o.val) m
  have h2 := Nat.mod_add_div (b/n+h+o.val) m
  have h3 := Nat.mod_lt (b/n+o.val) hm
  have h4 := Nat.mod_lt (b/n+h+o.val) hm
  have hl := Nat.div_le_div_right (show b/n+o.val ≤ b/n+h+o.val by omega) (c := m)
  rcases hl.eq_or_lt with he|he
  · rw [he] at h1
    left;omega
  · right
    have hx := Nat.mul_le_mul_left m (Nat.succ_le_of_lt he)
    rw [Nat.mul_succ] at hx
    have hu : (b/n+h+o.val)/m < (b/n+o.val)/m + H := by
      by_contra! hn
      have := Nat.mul_le_mul_left m hn
      rw [Nat.mul_add,Nat.mul_comm m H] at this
      omega
    exact ⟨idx_ne hH he hu,by omega⟩



theorem independent_rho (hq : 2 ≤ q) {i j : Fin H} (h : i ≠ j) (x y : ZMod q) :
    avg (fun p : Fin H → ZMod q => rho (x+p i) (y+p j)) = 0 := by
  let f (u : ZMod q) (p : Fin H → ZMod q) := rho (x+p i+u) (y+p j)
  have he (u : ZMod q) : avg (f u) = avg (f 0) := by
    let v : Fin H → ZMod q := fun k => if k=i then u else 0
    unfold avg
    congr 1
    simpa [f,v,Equiv.coe_addRight,h.symm,add_assoc] using
      Equiv.sum_comp (Equiv.addRight v) (f 0)
  have hh := sum_avg f
  have ht (p : Fin H → ZMod q) : ∑ u, f u p = 0 := by
    rw [← avg_mul_card]
    exact (congrArg (· * (Fintype.card (ZMod q):ℝ)) (avg_rho hq (x+p i) (y+p j))).trans (zero_mul _)
  simp only [ht,avg_const,he,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hh
  simpa [f] using (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne q))

abbrev Sample (q m n H : ℕ) := Fin m × Fin m × Perms m n × (Fin H → ZMod q)

def Design.col (v : Design q m n a d g) (hm : 0 < m) (hH : 0 < H)
    (b : ℕ) (p : Sample q m n H) :=
  v.v p.2.1 (cell hm n b p.1) (p.2.2.1 (cell hm n b p.1) (idx (by have := v.hn;omega) b))
    + p.2.2.2 (idx hH (block m n b p.1))

omit [NeZero q] in
theorem Design.period (v : Design q m n a d g) (hm : 0 < m) (hH : 0 < H)
    (b : ℕ) (p : Sample q m n H) : v.col hm hH (b+n*(m*H)) p = v.col hm hH b p := by
  have hn : 0 < n := by have := v.hn;omega
  have he : (b+n*(m*H))/n+p.1.val = b/n+p.1.val+m*H := by rw [Nat.add_mul_div_left _ _ hn];omega
  unfold Design.col cell block idx
  simp only [he,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hm,Nat.add_mod_right]

theorem Design.decompose (v : Design q m n a d g) (hm : 0 < m) (hH : 0 < H)
    (hq : 2 ≤ q) (hn : 0 < n) (b c : ℕ) :
    avg (fun p => rho (v.col hm hH b p) (v.col hm hH c p)) =
      avg (fun o : Fin m => (if idx hH (block m n b o) = idx hH (block m n c o)
        then (1:ℝ) else 0) *
        avg (fun k => corr (v.v k) (cell hm n b o) (cell hm n c o) (idx hn b) (idx hn c))) := by
  rw [avg_prod]
  congr 1
  funext o
  unfold Design.col corr
  rw [avg_prod,←mul_avg]
  congr 1
  funext k
  rw [avg_prod,← mul_avg]
  congr 1
  funext p
  dsimp only
  split
  · rename_i he
    simp only [he,rho_shift,avg_const,one_mul]
  · rename_i he
    rw [independent_rho hq he,zero_mul]

theorem Design.blocks (v : Design q m n a d g) (hm : 0 < m) (hH : 0 < H)
    (hq : 2 ≤ q) (ha : 0 < a) (b c : ℕ) (hbc : b < c) (h : ℕ)
    (hc : c/n = b/n+h) (hh : h+m ≤ H*m) :
    (g*n)*avg (fun i => rho (v.col hm hH b i) (v.col hm hH c i)) ≤
      (m-h:ℕ)*(2*max a (a*h)-d+a)/m := by
  have hn := lt_trans Nat.one_pos v.hn
  rw [v.decompose hm hH hq hn,← mul_avg,← shifted hm (b/n)]
  apply avg_mono
  intro o
  rcases block_cases hm hH b c h hc hh o with ⟨he,hs,ht⟩|⟨he,ht⟩
  · unfold cell at ht; rw [ite_eq_left (congrArg (idx hH) he),one_mul,ite_eq_left ht]
    have hd : cell hm n b o = cell hm n c o → idx hn b ≠ idx hn c := by
      intro eq
      rw [eq] at hs
      have h0 : h=0 := by omega
      have h1 := Nat.mod_add_div b n
      have h2 := Nat.mod_add_div c n
      rw [hc,h0,add_zero] at h2
      apply idx_ne hn hbc
      have := Nat.mod_lt c hn;omega
    have hlag : |lag a (cell hm n b o) (cell hm n c o)| = a*h := by
      rw [lag,hs,Nat.cast_add,abs_mul,abs_of_pos ha]
      simp
    have hv := v.bound _ _ _ _ hd
    rw [hlag] at hv; exact hv.le
  · unfold cell at ht; rw [ite_eq_right he,zero_mul,mul_zero,ite_eq_right (not_lt.mpr ht)]
theorem attenuate (ha : 0 < a) (hw : (m:ℝ)*a^2=1) (hd : d ≤ 4) {h : ℕ} (hh : h ≤ m) :
    (m-h:ℕ)*(2*max a (a*h)-d+a)/m ≤ 2*a*h-d+5*a := by
  have hm : (m:ℝ) ≠ 0 := by intro he;rw [he,zero_mul] at hw;norm_num at hw
  have he : (1:ℝ)/m = a^2 := by rw [div_eq_iff hm,mul_comm,hw]
  have hh' : ((m-h:ℕ):ℝ) = (m:ℝ)-h := Nat.cast_sub hh
  have hmax : max a (a*h) ≤ a*h+a := max_le
    (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right ha.le)
  have h1 : ((m-h:ℕ):ℝ)*(2*max a (a*h)-d+a)/m ≤
      ((m-h:ℕ):ℝ)*(2*(a*h+a)-d+a)/m := by
    gcongr
  apply h1.trans
  rw [hh',div_eq_mul_one_div,he]
  have h2 : (a*h)*(d-2*a*h) ≤ 2 := by
    nlinarith [sq_nonneg (a*h-1),mul_le_mul_of_nonneg_left hd (show 0 ≤ a*h by positivity)]
  linarith only [congrArg (fun x => x*(2*(a*h+a)-d+a)) hw,
    mul_le_mul_of_nonneg_left h2 ha.le,show 0 ≤ a^3*h by positivity]


theorem Design.cellBound (v : Design q m n a d g) (hm : 0 < m) (hH : 0 < H)
    (hq : 2 ≤ q) (ha : 0 < a) (hw : (m:ℝ)*a^2=1) (hd : d ≤ 4)
    (ha' : a ≤ 1/10) (b c : ℕ) (hbc : b < c) (h : ℕ)
    (hc : c/n = b/n+h) (hh : h+m ≤ H*m) :
    (g*n)*avg (fun i => rho (v.col hm hH b i) (v.col hm hH c i)) ≤
      2*a*(min h m)-d+5*a := by
  apply (v.blocks hm hH hq ha b c hbc h hc hh).trans
  by_cases hl : h ≤ m
  · rw [min_eq_left hl]
    exact attenuate ha hw hd hl
  rw [min_eq_right (by omega),Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_mul,zero_div]
  have h2 : 10 ≤ m*a := by apply le_of_mul_le_mul_right _ ha;nlinarith
  nlinarith

end InfoTheory.PaperProofs.LeeWeightFCLC.Ach

/-! ## Piece -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Ach
open Finset
open scoped Classical

open Real
variable {q t r v B H m n P : ℕ} {D a d g e : ℝ}

def Piece (q t r : ℕ) (D : ℝ) (G : ℕ → ℕ → ℝ) :=
  ∃ p : ℕ → Word q r, ∀ i j, i < j → j-i ≤ 2*t →
    D*(∑ k, rho (p i k) (p j k)) ≤ G i j

variable {G F : ℕ → ℕ → ℝ}

theorem Piece.pack {ι : Type} [Fintype ι] (hc : Fintype.card ι = r)
    (p : ℕ → ι → ZMod q) (hp : ∀ i j, i < j → j-i ≤ 2*t →
    D*(∑ k, rho (p i k) (p j k)) ≤ G i j) : Piece q t r D G := by
  let z := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => p i ∘ z,fun i j h₁ h₂ => ?_⟩
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp z (fun k => rho (p i k) (p j k))]
  exact hp i j h₁ h₂

theorem Piece.add (h : Piece q t r D G) (h' : Piece q t v D F) :
    Piece q t (r+v) D (fun i j => G i j + F i j) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨u,hu⟩ := h'
  refine ⟨fun i => Fin.append (p i) (u i), fun i j hij ht => ?_⟩
  simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,mul_add]
  exact add_le_add (hp i j hij ht) (hu i j hij ht)

theorem Piece.mono (h : Piece q t r D G)
    (he : ∀ i j, i < j → j-i ≤ 2*t → G i j ≤ F i j) : Piece q t r D F := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun i j h₁ h₂ => (hp i j h₁ h₂).trans (he i j h₁ h₂)⟩

theorem mod_period {β : Type} (f : ℕ → β) (h : ∀ i, f (i+P) = f i) (i : ℕ) :
    f (i%P) = f i := by
  have he (m : ℕ) : f (i%P+P*m) = f (i%P) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]
  simpa only [Nat.mod_add_div] using (he (i/P)).symm

def Concentrates (P r : ℕ) (D e : ℝ) := 4*r*log ((P:ℝ)^2+1)*D^2 ≤ e^2

theorem sample {β : Type} [Fintype β] [Nonempty β] (hq : 2 ≤ q)
    (hD : 0 < D) (he : 0 ≤ e) (hc : Concentrates P r D e) (hP : 0 < P)
    (p : ℕ → β → ZMod q) (hp : ∀ i x, p (i+P) x = p i x) :
    Piece q t r D (fun i j => D*r*avg (fun x => rho (p i x) (p j x)) + e) := by
  let f (z : Fin P × Fin P) (_ : Fin r) (x : β) := rho (p z.1.val x) (p z.2.val x)
  obtain ⟨u,hu⟩ := select f (fun _ _ _ => rho_abs hq _ _) (div_nonneg he hD.le)
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,← sq,div_pow,
      le_div_iff₀ (by positivity : 0 < D^2)];exact hc)
  refine ⟨fun i k => p i (u k),fun i j _ _ => ?_⟩
  have h := hu (idx hP i,idx hP j)
  have hx (z : ℕ) : p (z%P) = p z := mod_period p (fun i => funext (hp i)) z
  simp only [f,idx,hx,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hh := mul_le_mul_of_nonneg_left h hD.le
  rw [mul_add,mul_div_cancel₀ _ hD.ne',← mul_assoc] at hh
  exact hh

variable [NeZero q]

theorem filler (hq : 2 ≤ q) (hD : 0 < D) (he : 0 ≤ e)
    (hc : Concentrates (2*t+1) r D e) :
    Piece q t r D (fun _ _ => e) := by
  let ht : 0 < 2*t+1 := by omega
  let p (i : ℕ) (f : Fin (2*t+1) → ZMod q) := f (idx ht i)
  apply (sample (t := t) hq hD he hc ht p (by intro i x; simp [p,idx])).mono
  intro i j hij hj
  have h := independent_rho hq (idx_ne ht hij (show j < i+(2*t+1) by omega)) 0 0
  simp only [zero_add] at h
  simp [p,h]

def blockCap (m n B : ℕ) (a d s cost : ℝ) (i j : ℕ) :=
  if i/B=j/B then cost else s/2*(2*a*(min (j/B/n-i/B/n) m)-d+5*a)

theorem covariance (v : Design q m n a d g) (hm : 0 < m) (hH : 2*t+m ≤ H*m)
    (hq : 2 ≤ q) (ha : 0 < a) (hw : (m:ℝ)*a^2=1) (hd : d ≤ 4)
    (ha' : a ≤ 1/10) (hB : 0 < B) {s : ℝ} (hs : 0 < s) (hD : 0 < D) (he : 0 ≤ e)
    (hc : Concentrates (B*(n*(m*H))) r D e)
    (hg : s/2*(g*n) = D*r) :
    Piece q t r D (fun i j => blockCap m n B a d s (D*r) i j + e) := by
  have hn := lt_trans Nat.one_pos v.hn
  have hh : 0 < H := by by_contra! h;rw [show H=0 by omega,zero_mul] at hH;omega
  let : NeZero m := ⟨hm.ne'⟩
  let p (i : ℕ) := v.col hm hh (i/B)
  have hp (i : ℕ) (x : Sample q m n H) : p (i+B*(n*(m*H))) x = p i x := by
    unfold p
    rw [Nat.add_mul_div_left _ _ hB,v.period]
  apply (sample (t := t) hq hD he hc (by positivity) p hp).mono
  intro i j hij hj
  unfold blockCap p
  apply add_le_add_left
  split
  · rename_i he
    simp [he,rho_self,avg_const]
  rename_i hne
  have h₁ : i/B < j/B := lt_of_le_of_ne (Nat.div_le_div_right hij.le) hne
  have h₂ : i/B/n ≤ j/B/n := Nat.div_le_div_right h₁.le
  have h₃ := bin_gap hn h₁
  have h₄ := bin_gap hB hij
  have hx := v.cellBound hm hh hq ha hw hd ha' _ _ h₁ (j/B/n-i/B/n) (by omega) (by omega)
  rw [← hg,mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

end InfoTheory.PaperProofs.LeeWeightFCLC.Ach
