module
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Packing
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Nat.Choose.Bounds
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Regular
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Joint order and two-term bounds in the linear regime. -/
@[expose] public section
noncomputable section

/-! ## Balls -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Joint
open Finset
open scoped Classical

variable {r t q k M n w : ℕ} [NeZero q]
def picks (r t : ℕ) :=
  (Fintype.piFinset fun _ : Fin r => range (t+1)).filter (fun f => ∑ i, f i ≤ t)

theorem picked {f : Fin r → ℕ} : f ∈ picks r t ↔ ∑ i, f i ≤ t := by
  simp only [picks,mem_filter,Fintype.mem_piFinset,mem_range,and_iff_right_iff_imp]
  exact fun h i => Nat.lt_succ_of_le ((single_le_sum (f := f) (by simp) (mem_univ i)).trans h)

theorem count (r t : ℕ) : (picks r t).card = (t+r).choose r := by
  let E : (picks r t) ≃ {f : Option (Fin r) → ℕ // ∑ i, f i = t} := {
    toFun := fun f => ⟨fun i => i.elim (t-∑ j, f.val j) f.val,by
      rw [Fintype.sum_option];exact Nat.sub_add_cancel (picked.mp f.property)⟩
    invFun := fun f => ⟨fun i => f.val (some i),picked.mpr (by
      have h := f.property
      rw [Fintype.sum_option] at h
      omega)⟩
    left_inv := fun _ => rfl
    right_inv := by
      intro f
      have h := f.property
      rw [Fintype.sum_option] at h
      apply Subtype.ext
      funext i
      cases i with
      | none => exact Nat.sub_eq_of_eq_add h.symm
      | some => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr (E.trans
    (Sym.equivNatSumOfFintype (Option (Fin r)) t).symm),Sym.card_sym_eq_choose]
  simp only [Fintype.card_option,Fintype.card_fin]
  rw [show r+1+t-1=t+r by omega,← Nat.choose_symm (show t ≤ t+r by omega),Nat.add_sub_cancel_left]

def good (r t k : ℕ) := (picks r t).filter fun f => ∀ i, f i < k

theorem good_count (r t k : ℕ) :
    (t+r).choose r ≤ (good r t k).card + r*((t-k)+r).choose r := by
  let bad (j : Fin r) := (picks r t).filter fun f => k ≤ f j
  have hb (j : Fin r) : (bad j).card ≤ (picks r (t-k)).card := by
    let g (f : Fin r → ℕ) i := f i - (if i=j then k else 0)
    have hg (f : Fin r → ℕ) (hf : f ∈ bad j) (i : Fin r) :
        g f i + (if i=j then k else 0) = f i := by
      have := (mem_filter.mp hf).2
      unfold g
      split <;> subst_vars <;> omega
    apply card_le_card_of_injOn g
    · intro f hf
      have h := congrArg (fun u : Fin r → ℕ => ∑ i, u i) (funext (hg f hf))
      simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at h
      have := picked.mp (mem_filter.mp hf).1
      exact picked.mpr (by omega)
    · intro f hf l hl he
      funext i
      rw [← hg f hf i,← hg l hl i,he]
  have hh : picks r t ⊆ good r t k ∪ univ.biUnion bad := by
    intro f hf
    by_cases h : ∀ j, f j < k
    · exact mem_union_left _ (mem_filter.mpr ⟨hf,h⟩)
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hf,hj⟩⟩)
  rw [← count,← count]
  refine (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  simpa using (card_biUnion_le.trans (sum_le_sum (s := univ) (fun i _ => hb i)))
theorem space_card (q r : ℕ) [NeZero q] : Fintype.card (Word q r) = q^r := by
  simp [Word,ZMod.card]

theorem pack {α : Type} [Fintype α] (p : ℕ → Word q r) (hp : Chain 1 t p)
    (f : α → Fin r → ℕ) (hf : Function.Injective f) (hq : ∀ a i, f a i < q)
    (hw : ∀ a, ∑ i, gap (f a i) k ≤ w) (hM : M+2*w ≤ 2*t+1) :
    M * Fintype.card α ≤ q^r := by
  let g (a : Fin M × α) : Word q r := fun i => p a.1 i + (f a.2 i:ZMod q)
  have hinj : Function.Injective g := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    have hh (i : Fin r) : p a i + (f x i:ZMod q) = p b i + (f y i:ZMod q) := congrFun he i
    have hab : a=b := by
      by_contra h
      have h₀ := hp a b (by simpa using Fin.val_ne_of_ne h)
      have h₁ : leeDist (p a) (p b) ≤ w+w := by
        refine le_trans (sum_le_sum (fun i _ => shift_bound (hq x i) (hq y i) (hh i) k)) ?_
        rw [sum_add_distrib]
        exact Nat.add_le_add (hw x) (hw y)
      unfold gap at h₀
      omega
    subst b
    have hxy : x=y := hf (funext fun i => shift_inj (hq x i) (hq y i) (hh i))
    rw [hxy]
  simpa only [Fintype.card_prod,Fintype.card_fin,space_card] using Fintype.card_le_of_injective g hinj

theorem cube (ht : 1 ≤ t) (hq : 2 ≤ q) (hr : red .wt q 1 t ≤ r) :
    (t+1)*(t/(2*r)+1)^r ≤ q^r := by
  have h₁ := (adjacent (m := .wt) (t := t) hq one_pos).trans (Nat.mul_le_mul_right _ hr)
  have hr' : 0 < r := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at h₁;omega)
  let k := t/(2*r)
  have hk : 2*r*k ≤ t := Nat.mul_div_le _ _
  have hkq : k < q := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*r))
    have := Nat.mul_le_mul_left r (show half q ≤ q by unfold half;omega)
    nlinarith
  obtain ⟨p,_,hp⟩ := pad (red_spec hq one_pos).1 hr
  let f (x : Fin r → Fin (k+1)) (i : Fin r) := (x i).val
  have hf : Function.Injective f := fun _ _ he => funext fun i => Fin.ext (congrFun he i)
  have hq' (x : Fin r → Fin (k+1)) (i : Fin r) : f x i < q := by unfold f;omega
  have hw (x : Fin r → Fin (k+1)) : ∑ i, gap (f x i) 0 ≤ r*k := by
    simpa using (sum_le_sum (s := univ) (fun i _ => show gap (f x i) 0 ≤ k by unfold gap f;omega))
  simpa [Fintype.card_fun,k] using pack p hp f hf hq' hw (show t+1+2*(r*k) ≤ 2*t+1 by nlinarith)

theorem signed (ht : M+2*(n+r) ≤ 2*t+1) (hq : 2*k < q) (hQ : 2 ≤ q)
    (hr : red .wt q 1 t ≤ r) : M * (2^r * (good r n k).card) ≤ q^r := by
  obtain ⟨p,_,hp⟩ := pad (red_spec hQ one_pos).1 hr
  let A := (Fin r → Bool) × (good r n k)
  let f (a : A) (i : Fin r) := if a.1 i then k + (a.2.val i+1) else k - (a.2.val i+1)
  have h (a : A) (i : Fin r) : a.2.val i < k := (mem_filter.mp a.2.property).2 i
  have hf : Function.Injective f := by
    intro a b he
    have hh (i : Fin r) : a.1 i=b.1 i ∧ a.2.val i=b.2.val i := by
      have hh := congrFun he i
      have ha := h a i
      have hb := h b i
      unfold f at hh
      cases h₁ : a.1 i <;> cases h₂ : b.1 i <;> simp [h₁,h₂] at hh ⊢ <;> omega
    exact Prod.ext (funext fun i => (hh i).1) (Subtype.ext (funext fun i => (hh i).2))
  have hq' (a : A) (i : Fin r) : f a i < q := by have := h a i;unfold f;split <;> omega
  have hw (a : A) : ∑ i, gap (f a i) k ≤ n+r := by
    have he (i : Fin r) : gap (f a i) k = a.2.val i+1 := by
      have := h a i
      unfold gap f
      split <;> omega
    simp only [he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    exact Nat.add_le_add_right (picked.mp (mem_filter.mp a.2.property).1) _
  simpa [A,Fintype.card_fun] using pack p hp f hf hq' hw ht
def near (x : Word q r) (D : ℕ) := univ.filter (fun y => leeDist x y ≤ D)

theorem near_card (x : Word q r) (D : ℕ) :
    (near x D).card ≤ 2^r*(D+r).choose r := by
  let f (y : near x D) : (Fin r → Bool) × picks r D :=
    ⟨fun i => decide ((x i-y.val i).val ≤ half q),
     ⟨fun i => lee (x i-y.val i),picked.mpr (mem_filter.mp y.property).2⟩⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    funext i
    have h := congrFun (congrArg Prod.fst he) i
    have h' := congrFun (congrArg (fun x => x.2.val) he) i
    simp only [f,decide_eq_decide,lee,half] at h h'
    have h₁ := (x i-a.val i).val_lt
    have h₂ := (x i-b.val i).val_lt
    have he' : (x i-a.val i).val = (x i-b.val i).val := by omega
    exact sub_right_inj.mp (ZMod.val_injective q he')
  simpa [count] using Fintype.card_le_of_injective f hf

theorem greedy {D : ℕ} (h : M*(2^r*(D+r).choose r) < q^r) :
    ∃ p : Fin (M+1) → Word q r, ∀ i j, i ≠ j → D < leeDist (p i) (p j) := by
  induction M with
  | zero => exact ⟨fun _ => 0,fun i j hij => (hij (by omega)).elim⟩
  | succ M ih =>
    obtain ⟨p,hp⟩ := ih ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt h)
    let bad := univ.biUnion fun i => near (p i) D
    have hb : bad.card < (univ : Finset (Word q r)).card := by
      rw [card_univ,space_card]
      apply lt_of_le_of_lt _ h
      simpa using (card_biUnion_le.trans (sum_le_sum (s := univ) (fun i _ => near_card (p i) D)))
    obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hb
    have hg (i : Fin (M+1)) : D < leeDist (p i) x := by
      by_contra! hh
      exact hx (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
    refine ⟨Fin.cons x p,fun i j => ?_⟩
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp only [ne_eq,not_true_eq_false,false_implies,Fin.cons_zero,Fin.cons_succ,
        Fin.succ_inj]
    · intro;rw [dist_symm];apply hg
    · intro;apply hg
    · apply hp

theorem regular_bound (hq : 2 ≤ q)
    (h : 2*t*(2^r*(2*t+r).choose r) < q^r) :
    regMin q (2*t+1) (2*t) ≤ r := by
  obtain ⟨p,hp⟩ := greedy h
  exact (regular_spec hq _ _).2 ⟨p,fun i j hij => (hp i j hij).le⟩


end InfoTheory.PaperProofs.LeeWeightFCLC.Joint

/-! ## Global -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Joint
open Finset
open scoped Classical

open Real
variable {t q r n : ℕ} [NeZero q] {U V R : ℝ}

def scale (U V : ℝ) := 1+U+V/log (2+V/U)
def joint (q t : ℕ) := scale ((t:ℝ)/q) (log (t+1))

theorem log_two : 1/2 ≤ log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
  norm_num at h
  linarith

theorem scale_lower (hu : 0 < U) (hv : 0 < V) (hr : 1 ≤ R) (hur : 4*U ≤ R)
    (h : V ≤ R*log (2*R/U)) : scale U V ≤ 4*R := by
  have hh : 0 ≤ V/U := by positivity
  have hl := log_two.trans (log_le_log (by norm_num) (show 2 ≤ 2+V/U by linarith))
  have hc : V/log (2+V/U) ≤ 2*R := by
    rw [div_le_iff₀ (by linarith)]
    rcases le_total V R with he|he
    · nlinarith
    have ht : 2*R/U ≤ (2+V/U)^2 := by
      rw [mul_div_assoc]
      nlinarith [div_le_div_of_nonneg_right he hu.le]
    have hg := log_le_log (by positivity) ht
    rw [log_pow] at hg
    norm_num at hg
    nlinarith
  unfold scale
  linarith

theorem lower (ht : 1 ≤ t) (hq : 2 ≤ q) (hr : red .wt q 1 t ≤ r) :
    joint q t ≤ 4*r := by
  have h₁ := (adjacent (m := .wt) (t := t) hq one_pos).trans (Nat.mul_le_mul_right _ hr)
  have hr' : 0 < r := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at h₁;omega)
  have hc := cube ht hq hr
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr'
  have hu : (0:ℝ) < t/(q:ℝ) := by positivity
  have hv := log_pos (show (1:ℝ)<t+1 by linarith)
  refine scale_lower hu hv hr₁ ?_ ?_
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast (show 4*t ≤ r*q by nlinarith [Nat.mul_le_mul_left r (show 2*half q ≤ q by unfold half;omega)])
  have hh : (t:ℝ)/(2*r) ≤ (↑(t/(2*r)):ℝ)+1 := by
    have hg : t ≤ (t/(2*r)+1)*(2*r) := by
      have := Nat.mod_lt t (show 0 < 2*r by positivity)
      nlinarith [Nat.mod_add_div t (2*r)]
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hg
  have h : (t:ℝ)+1 ≤ (2*r/(t/(q:ℝ)))^r := by
    rw [show (2*r/(t/(q:ℝ))) = q/((t:ℝ)/(2*r)) by field_simp,div_pow,
      le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh r)
      (by positivity)) ?_
    exact_mod_cast hc
  have hh' := log_le_log (by positivity) h
  rwa [log_pow] at hh'

theorem crude_upper (ht : 1 ≤ t) (hq : 2 ≤ q) :
    regular q t ≤ 8*t := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    (show 1 ≤ 4*t by omega) (show (1:ℕ) < 2 by decide)
  let u := j+1
  let F := GaloisField 2 u
  let _ := Fintype.ofFinite F
  have hc : Fintype.card F = 2^u := by
    rw [← Nat.card_eq_fintype_card];exact GaloisField.card _ _ (by unfold u;omega)
  obtain ⟨f,hf⟩ := inner_even (F := F) (q := 2) le_rfl (by decide)
  have hM : Fintype.card (Fin (2*t+1)) ≤ Fintype.card F := by
    rw [Fintype.card_fin,hc];unfold u;omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hM
  let p (i : Fin (2*t+1)) : Word q (Fintype.card F-1) := fun j => ↑(f (g i) j).val
  have h : Regular q (2*t+1) (2*t) (Fintype.card F-1) := by
    refine ⟨p,fun i l hil => ?_⟩
    have hl : 2*t ≤ leeDist (f (g i)) (f (g l)) := by
      apply Nat.cast_le (α := ℝ) |>.mp
      rw [hf _ _ (g.injective.ne hil),hc,delta_even le_rfl (by decide)]
      have hg : 4*(t:ℝ) < (2:ℝ)^u := by exact_mod_cast hj'
      norm_num [half]
      linarith
    refine hl.trans (sum_le_sum (fun j _ => ?_))
    let x := f (g i) j
    let y := f (g l) j
    change lee (x-y) ≤ lee ((x.val:ZMod q)-(y.val:ZMod q))
    have hx := x.val_lt
    have hy := y.val_lt
    unfold lee
    rw [sub_value,sub_value (q := q),ZMod.val_natCast_of_lt (hx.trans_le hq),
      ZMod.val_natCast_of_lt (hy.trans_le hq)]
    split_ifs <;> omega
  exact ((regular_spec hq _ _).2 h).trans (by rw [hc];unfold u;rw [pow_succ];omega)
theorem scale_upper (hu : 0 < U) (hv : 0 < V) (hr : 256*scale U V ≤ R) :
    1 ≤ scale U V ∧ 2*V < R*log (R/(24*U)) := by
  let y := 2+V/U
  have hy : 2 ≤ y := by unfold y;linarith [show 0 ≤ V/U by positivity]
  have hl := log_two.trans (log_le_log (by norm_num) hy)
  have hl' : 0 < log y := by linarith
  have hz : 0 < V/log y := by positivity
  have he : scale U V = 1+U+V/log y := rfl
  have hr' : 0 < R := by linarith
  refine ⟨by linarith,?_⟩
  have h₁ : sqrt y*log y ≤ 2*y := by
    have hh := log_le_sub_one_of_pos (show 0 < sqrt y by positivity)
    rw [Real.log_sqrt (by linarith)] at hh
    nlinarith [sqrt_nonneg y,sq_sqrt (show 0 ≤ y by linarith)]
  have h₂ : sqrt y ≤ R/(24*U) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hl'
    have hu' : y*U = 2*U+V := by unfold y;field_simp
    have hz' := mul_le_mul_of_nonneg_right hr hl'.le
    rw [he,mul_assoc,add_mul,div_mul_cancel₀ _ hl'.ne'] at hz'
    linarith only [hu,hz',hl',hu',mul_le_mul_of_nonneg_right h₁ hu.le,
      mul_le_mul_of_nonneg_right hl hu.le,hv]
  have h₃ := log_le_log (by positivity) h₂
  rw [log_sqrt (by linarith)] at h₃
  have h₄ := mul_le_mul_of_nonneg_right hr hl'.le
  rw [he,mul_assoc,add_mul,div_mul_cancel₀ _ hl'.ne'] at h₄
  nlinarith

theorem factorial_bound (hr : 1 ≤ r) :
    ((r:ℝ)/3)^r ≤ r.factorial := by
  apply le_trans _ (Stirling.le_factorial_stirling r)
  have hpi : 1 ≤ sqrt (2*π*r) := by
    rw [le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.two_le_pi,show (1:ℝ) ≤ r by exact_mod_cast hr]
  apply le_trans _ (le_mul_of_one_le_left (by positivity) hpi)
  gcongr
  exact Real.exp_one_lt_three.le

theorem greedy_real (hq : 2 ≤ q)
    (h : 2*t*(2*(2*t+(r:ℝ)))^r < (q:ℝ)^r*r.factorial) :
    regular q t ≤ r := by
  apply regular_bound hq
  apply Nat.cast_lt (α := ℝ) |>.mp
  have hh := Nat.choose_le_pow_div (α := ℝ) r (2*t+r)
  rw [le_div_iff₀ (by positivity)] at hh
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α := ℝ) r.factorial)
  rw [mul_pow] at h
  push_cast at hh ⊢
  linarith only [h,mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*t*(2:ℝ)^r by positivity)]

theorem upper (ht : 1 ≤ t) (hq : 2 ≤ q) :
    (regular q t:ℝ) ≤ 1028*joint q t := by
  let r := ⌈256*joint q t⌉₊
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hu : (0:ℝ) < t/(q:ℝ) := by positivity
  have hv := log_pos (show (1:ℝ)<t+1 by linarith)
  have hr : 256*joint q t ≤ r := Nat.le_ceil _
  obtain ⟨h₁,h₂⟩ := scale_upper hu hv hr
  change 1 ≤ joint q t at h₁
  have hr' : (r:ℝ) < 256*joint q t+1 := Nat.ceil_lt_add_one (by positivity)
  have hr₁ : (1:ℝ) ≤ r := by linarith
  rcases lt_or_ge (2*t) r with he|he
  · have hh : (regular q t:ℝ) ≤ 8*t := by exact_mod_cast crude_upper ht hq
    have hh' : 2*(t:ℝ) < r := by exact_mod_cast he
    linarith
  have hh : log (2*t:ℝ) ≤ 2*log (t+1) := by
    have h := log_le_log (show (0:ℝ)<2*t by positivity) (show 2*(t:ℝ) ≤ (t+1:ℝ)^2 by nlinarith)
    rw [log_pow] at h
    norm_num at h
    exact h
  have hx := hh.trans_lt h₂
  rw [← log_pow,log_lt_log_iff (by positivity) (by positivity)] at hx
  have hy : (r:ℝ) ≤ 2*t := by exact_mod_cast he
  have hg : 2*t*(2*(2*t+(r:ℝ)))^r < (q:ℝ)^r*r.factorial := by
    calc
      _ ≤ 2*t*(8*(t:ℝ))^r := by gcongr _*?_^_; linarith
      _ < (r/(24*((t:ℝ)/q)))^r*(8*(t:ℝ))^r := by gcongr
      _ = (q:ℝ)^r*((r:ℝ)/3)^r := by rw [← mul_pow,← mul_pow];congr 1;field_simp;norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_bound (by exact_mod_cast hr₁)) (by positivity)
  linarith [Nat.cast_le (α := ℝ) |>.mpr (greedy_real hq hg)]


end InfoTheory.PaperProofs.LeeWeightFCLC.Joint

/-! ## Expansion -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Joint
open Finset
open scoped Classical

open Filter Real
open scoped Topology
def A (t : ℕ) := log t
def B (t : ℕ) := log (A t)
def C (t : ℕ) := log (B t)
def μ (t : ℕ) := A t/(B t)^2
def expansion (k : ℝ) (t : ℕ) := μ t*(B t+C t+k)
def trial (k : ℝ) (t : ℕ) := ⌊expansion k t⌋₊
def residue (k : ℝ) (t : ℕ) := (trial k t:ℝ)/μ t-B t-C t
def offset (k : ℝ) (t : ℕ) := (C t+residue k t)/B t

theorem A_top : Tendsto A atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
theorem B_top : Tendsto B atTop atTop := tendsto_log_atTop.comp A_top
theorem C_top : Tendsto C atTop atTop := tendsto_log_atTop.comp B_top

theorem μ_top : Tendsto μ atTop atTop := by
  have hh := ((isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1 by norm_num)).tendsto_div_nhds_zero).comp A_top
  have hl : Tendsto (fun t => (B t)^2/A t) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · apply hh.congr
      intro t
      simp [B]
    · filter_upwards [A_top.eventually (eventually_gt_atTop 0),
        B_top.eventually (eventually_gt_atTop 0)] with t ha hb
      exact show 0 < (B t)^2/A t by positivity
  apply (tendsto_inv_nhdsGT_zero.comp hl).congr
  intro t
  simp [μ]

theorem expansion_top (k : ℝ) : Tendsto (expansion k) atTop atTop :=
  μ_top.atTop_mul_atTop₀ (tendsto_atTop_mono' _ (by
    filter_upwards [C_top.eventually (eventually_ge_atTop (-k))] with t ht
    show B t ≤ B t + C t + k
    linarith) B_top)

theorem trial_top (k : ℝ) : Tendsto (trial k) atTop atTop :=
  tendsto_nat_floor_atTop.comp (expansion_top k)

theorem residue_limit (k : ℝ) : Tendsto (residue k) atTop (𝓝 k) := by
  have hl := (tendsto_const_nhds (x := (1:ℝ))).div_atTop μ_top
  have h := (tendsto_const_nhds (x := k)).sub hl
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [μ_top.eventually (eventually_gt_atTop 0)] with t ht
    unfold residue trial
    have hi := Nat.lt_floor_add_one (expansion k t)
    unfold expansion at *
    field_simp
    linarith
  · filter_upwards [μ_top.eventually (eventually_gt_atTop 0),
      (expansion_top k).eventually (eventually_ge_atTop 0)] with t ht he
    have hi := Nat.floor_le he
    unfold residue trial expansion
    unfold expansion at hi
    field_simp
    linarith

theorem offsets (k : ℝ) : Tendsto (offset k) atTop (𝓝 0) ∧
    Tendsto (fun t => B t*(offset k t)^2) atTop (𝓝 0) := by
  have h₀ := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).tendsto_div_nhds_zero.comp B_top
  have h₁ := (residue_limit k).div_atTop (tendsto_sqrt_atTop.comp B_top)
  have hl : Tendsto (fun t => (C t+residue k t)/sqrt (B t)) atTop (𝓝 0) := by
    have h := h₀.add h₁
    rw [zero_add] at h
    apply h.congr
    intro t
    simp only [Function.comp_def,C,sqrt_eq_rpow,add_div]
  constructor
  · apply (hl.div_atTop (tendsto_sqrt_atTop.comp B_top)).congr'
    filter_upwards [B_top.eventually (eventually_gt_atTop 0)] with t ht
    rw [Function.comp_apply,div_div,← sq,sq_sqrt ht.le,offset]
  · have hh := hl.pow 2
    norm_num at hh
    apply hh.congr'
    filter_upwards [B_top.eventually (eventually_gt_atTop 0)] with t ht
    rw [div_pow,sq_sqrt ht.le,offset]
    field_simp

theorem trial_eq (k : ℝ) {t : ℕ} (ha : 0 < A t) (hb : 0 < B t) :
    (trial k t:ℝ) = A t/B t*(1+offset k t) := by
  unfold offset residue μ
  field_simp
  ring

theorem trial_small (k : ℝ) :
    Tendsto (fun t => (trial k t:ℝ)/t) atTop (𝓝 0) := by
  have h₀ := (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h := (h₀.div_atTop B_top).mul ((offsets k).1.const_add 1)
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [A_top.eventually (eventually_gt_atTop 0),B_top.eventually (eventually_gt_atTop 0)]
    with t ha hb
  rw [trial_eq k ha hb]
  simp only [Function.comp_def,A,id_eq]
  ring
theorem trial_main (k : ℝ) :
    Tendsto (fun t => log (trial k t)-A t/trial k t) atTop (𝓝 k) := by
  obtain ⟨ho,ho'⟩ := offsets k
  have hh := ho.const_add 1
  rw [add_zero] at hh
  have hl := ((residue_limit k).add (hh.log (by norm_num))).sub (ho'.div hh (by norm_num))
  rw [log_one,add_zero,zero_div,sub_zero] at hl
  apply hl.congr'
  filter_upwards [A_top.eventually (eventually_gt_atTop 0),B_top.eventually (eventually_gt_atTop 0),
    hh.eventually (lt_mem_nhds zero_lt_one)] with t ha hb hp
  change 0 < 1+offset k t at hp
  rw [trial_eq k ha hb,log_mul (by positivity) hp.ne',log_div ha.ne' hb.ne']
  have he : B t*offset k t = C t+residue k t := by unfold offset;field_simp
  rw [show log (A t) = B t from rfl,show log (B t) = C t from rfl]
  rw [show A t/(A t/B t*(1+offset k t)) = B t/(1+offset k t) by field_simp]
  simp only [Pi.div_apply]
  field_simp
  nlinarith [congrArg (fun x => x*offset k t) he]

theorem stirling :
    Tendsto (fun n : ℕ => log n.factorial/n-log n) atTop (𝓝 (-1)) := by
  obtain ⟨a,ha,hl⟩ := Stirling.stirlingSeq_has_pos_limit_a
  have h₀ := (hl.log ha.ne').div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have h₁ := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have h := (h₀.add h₁).sub_const 1
  rw [zero_add,zero_sub] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_def,id_eq]
  rw [Stirling.log_stirlingSeq_formula,log_div (by positivity) (by positivity),log_exp]
  field_simp
  ring

def normalized (k : ℝ) (t : ℕ) := (log (trial k t).factorial - log t)/trial k t

theorem expansion_limit (k : ℝ) : Tendsto (normalized k) atTop (𝓝 (k-1)) := by
  have h := (trial_main k).add (stirling.comp (trial_top k))
  rw [← sub_eq_add_neg] at h
  apply h.congr
  intro t
  simp only [Function.comp_def,A,normalized]
  ring

theorem small_log (k : ℝ) (x : ℝ) (hx : 0 < x) :
    Tendsto (fun t => log (x*trial k t)/trial k t) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds (x := log x)).div_atTop tendsto_natCast_atTop_atTop).add
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop)
  rw [zero_add] at h
  apply (h.comp (trial_top k)).congr'
  filter_upwards [(trial_top k).eventually (eventually_gt_atTop 0)] with t ht
  simp [log_mul hx.ne' (by positivity : (trial k t:ℝ) ≠ 0),add_div]


end InfoTheory.PaperProofs.LeeWeightFCLC.Joint

/-! ## Linear -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Joint
open Finset
open scoped Classical

open Filter Real
open scoped Topology
variable {r n k t M q : ℕ} {z γ κ : ℝ}

theorem good_lower (_hz : 0 ≤ z) (hn : ((n-k+r:ℕ):ℝ) ≤ z*n)
    (hr : r*z^r ≤ 1/2) :
    (n:ℝ)^r ≤ 2*(good r n k).card*r.factorial := by
  have h₁ := Nat.pow_le_choose (α := ℝ) r (n+r)
  rw [div_le_iff₀ (by positivity),show n+r+1-r=n+1 by omega] at h₁
  have h₂ := Nat.choose_le_pow_div (α := ℝ) r (n-k+r)
  rw [le_div_iff₀ (by positivity)] at h₂
  have hh := h₂.trans (pow_le_pow_left₀ (by positivity) hn r)
  rw [mul_pow] at hh
  have h₃ := Nat.cast_le (α := ℝ) |>.mpr (good_count r n k)
  push_cast at h₃ h₁
  have h₄ : (n:ℝ)^r ≤ ((n:ℝ)+1)^r := by gcongr;linarith
  linarith only [h₁,h₄,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_right hr (show 0 ≤ (n:ℝ)^r by positivity),
    mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg r.factorial)]

theorem sphere_log [NeZero q] (hq : 2 ≤ q) (hr : red .wt q 1 t ≤ r)
    (hz : 0 ≤ z) (hn : ((n-k+r:ℕ):ℝ) ≤ z*n) (hr' : r*z^r ≤ 1/2)
    (hM : M+2*(n+r) ≤ 2*t+1) (hk : 2*k < q) (hMr : t ≤ 2*r*M)
    (ht : 0 < t) (hn' : 0 < n) (hrr : 0 < r) :
    log (2*n/(q:ℝ)) ≤ (log r.factorial-log t)/r + log (4*r)/r := by
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (signed hM hk hq hr)
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr hMr
  push_cast at h₁ h₂
  have h₃ : t*(2*(n:ℝ))^r ≤ (q:ℝ)^r*r.factorial*(4*r) := by
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (r:ℝ)*r.factorial by positivity),
      mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (2:ℝ)^r*n^r by positivity),
      mul_le_mul_of_nonneg_right (good_lower hz hn hr')
        (show 0 ≤ (r:ℝ)*M*2^r by positivity)]
  have h := log_le_log (by positivity) h₃
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow] at h
  rw [log_div (by positivity) (by positivity),← add_div,le_div_iff₀ (by positivity)]
  linarith

theorem greedy_log [NeZero q] (hq : 2 ≤ q)
    (ht : 0 < t) (hr : 0 < r)
    (h : log (2*(2*t+(r:ℝ))/q)+log 2/r < (log r.factorial-log t)/r) :
    regular q t ≤ r := by
  apply greedy_real hq
  rw [log_div (by positivity) (by positivity)] at h
  have hh := h
  field_simp at hh
  rw [← log_lt_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_mul (show (q:ℝ)^r ≠ 0 by positivity) (by positivity),log_pow]
  linarith
def alphabet (γ : ℝ) (t : ℕ) := ⌊γ*t⌋₊
def side (κ : ℝ) (t : ℕ) := t-(t/trial κ t + trial κ t)

theorem alpha_ratio (hγ : 0 < γ) :
    Tendsto (fun t => (alphabet γ t:ℝ)/t) atTop (𝓝 γ) :=
  (tendsto_nat_floor_mul_div_atTop hγ.le).comp tendsto_natCast_atTop_atTop

theorem alpha_top (hγ : 0 < γ) : Tendsto (alphabet γ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)

theorem sides (κ : ℝ) :
    Tendsto (fun t => (side κ t:ℝ)/t) atTop (𝓝 1) ∧
      ∀ᶠ t in atTop, t/trial κ t + trial κ t ≤ t ∧ t ≤ 2*trial κ t*(t/trial κ t) := by
  have hr := trial_top κ
  have hm : Tendsto (fun t => ((t/trial κ t:ℕ):ℝ)/t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hr) ?_ ?_
    · filter_upwards with t;positivity
    · filter_upwards [eventually_gt_atTop 0,hr.eventually (eventually_gt_atTop 0)] with t ht hh
      simp only [Function.comp_def]
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast Nat.div_mul_le_self t (trial κ t)
  have hl := hm.add (trial_small κ)
  rw [zero_add] at hl
  have he : ∀ᶠ t in atTop, t/trial κ t + trial κ t ≤ t ∧ t ≤ 2*trial κ t*(t/trial κ t) := by
    filter_upwards [hl.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
      eventually_gt_atTop 0,hr.eventually (eventually_gt_atTop 0)] with t h ht hp
    rw [← add_div,div_lt_iff₀ (by positivity),one_mul] at h
    have h₁ : t/trial κ t + trial κ t < t := by exact_mod_cast h
    have h₂ := Nat.mod_add_div t (trial κ t)
    have h₃ := Nat.mod_lt t hp
    have h₄ : 1 ≤ t/trial κ t := Nat.div_pos ((Nat.le_add_left _ _).trans h₁.le) hp
    exact ⟨h₁.le,by nlinarith⟩
  refine ⟨?_,he⟩
  have hx := hl.const_sub 1
  rw [sub_zero] at hx
  apply hx.congr'
  filter_upwards [he,eventually_gt_atTop 0] with t ht hh
  rw [side,Nat.cast_sub ht.1,Nat.cast_add]
  field_simp

theorem tail_bound (hγ : 0 < γ) (κ : ℝ) :
    ∀ᶠ t in atTop, ∃ z : ℝ, 0 ≤ z ∧
      ((side κ t-alphabet γ t/3+trial κ t:ℕ):ℝ) ≤ z*side κ t ∧
      trial κ t*z^(trial κ t) ≤ 1/2 := by
  let a := min (γ/16) (1/4)
  have ha : 0 < a := by unfold a;positivity
  have ha' : a ≤ 1/4 := min_le_right _ _
  have ha'' : a ≤ γ/16 := min_le_left _ _
  have hg := (tendsto_self_mul_const_pow_of_lt_one (show 0 ≤ 1-a by linarith)
    (by linarith)).comp (trial_top κ)
  filter_upwards [hg.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)),
    (trial_small κ).eventually (gt_mem_nhds (show 0 < a/2 by positivity)),
    (sides κ).1.eventually (lt_mem_nhds (show (1:ℝ)/2<1 by norm_num)),
    (alpha_ratio hγ).eventually (lt_mem_nhds (show 8*a < γ by linarith)),
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2/a))),
    eventually_gt_atTop 0] with t hh hr hn hq ht ht'
  refine ⟨1-a,by linarith,?_,le_of_lt hh⟩
  rw [div_lt_iff₀ (by positivity)] at hr
  rw [lt_div_iff₀ (by positivity)] at hn hq
  rw [div_lt_iff₀ ha] at ht
  have hn' : (side κ t:ℝ) ≤ t := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hk : (alphabet γ t:ℝ) ≤ 3*↑(alphabet γ t/3)+2 := by
    exact_mod_cast (show alphabet γ t ≤ 3*(alphabet γ t/3)+2 by omega)
  rw [Nat.cast_add]
  by_cases he : alphabet γ t/3 ≤ side κ t
  · rw [Nat.cast_sub he]
    nlinarith
  · rw [Nat.sub_eq_zero_of_le (by omega : side κ t ≤ alphabet γ t/3),Nat.cast_zero]
    nlinarith
theorem linear_lower (hγ : 0 < γ) (hk : κ < 1+log (2/γ)) :
    ∀ᶠ t in atTop, ∀ [NeZero (alphabet γ t)],
      expansion κ t ≤ red .wt (alphabet γ t) 1 t := by
  have hl := ((((sides κ).1.const_mul 2).div (alpha_ratio hγ) hγ.ne').log (by positivity))
  rw [mul_one] at hl
  have hh := (expansion_limit κ).add (small_log κ 4 (by norm_num))
  rw [add_zero] at hh
  filter_upwards [hh.eventually_lt hl (by linarith),
    (sides κ).2,tail_bound hγ κ,(trial_top κ).eventually (eventually_gt_atTop 0),
    (alpha_top hγ).eventually (eventually_ge_atTop 2),eventually_gt_atTop 0,
    (sides κ).1.eventually (lt_mem_nhds zero_lt_one)] with t he hs hz hr hq ht hn
  intro _
  by_contra! hc
  have hr' : red .wt (alphabet γ t) 1 t ≤ trial κ t := Nat.le_floor hc.le
  obtain ⟨z,hz,hnz,hrz⟩ := hz
  have hn' : 0 < side κ t := by
    by_contra! ha
    rw [Nat.eq_zero_of_le_zero ha,Nat.cast_zero,zero_div] at hn
    exact lt_irrefl _ hn
  have hM : t/trial κ t+2*(side κ t+trial κ t) ≤ 2*t+1 := by
    unfold side
    have := hs.1
    have := Nat.zero_le (t/trial κ t)
    omega
  have h := sphere_log hq hr' hz hnz hrz hM (by omega) hs.2 ht hn' hr
  simp only [Pi.div_apply,normalized] at he
  rw [show 2*((side κ t:ℝ)/t)/((alphabet γ t:ℝ)/t) = 2*side κ t/(alphabet γ t:ℝ) by
    field_simp] at he
  exact h.not_gt he

theorem linear_upper (hγ : 0 < γ) (hk : 1+log (4/γ) < κ) :
    ∀ᶠ t in atTop, ∀ [NeZero (alphabet γ t)],
      (regular (alphabet γ t) t:ℝ) ≤ expansion κ t := by
  have hl := (((((trial_small κ).const_add 2).const_mul 2).div (alpha_ratio hγ) hγ.ne').log
    (by positivity))
  have hh := hl.add ((tendsto_const_div_atTop_nhds_zero_nat (log 2)).comp (trial_top κ))
  rw [add_zero,add_zero,show (2:ℝ)*2=4 by norm_num] at hh
  filter_upwards [hh.eventually_lt (expansion_limit κ) (by linarith),
    (expansion_top κ).eventually (eventually_ge_atTop 0),
    (trial_top κ).eventually (eventually_gt_atTop 0),
    (alpha_top hγ).eventually (eventually_ge_atTop 2),eventually_gt_atTop 0] with t he hs hr hq ht
  intro _
  refine le_trans (Nat.cast_le.mpr (show regular (alphabet γ t) t ≤ trial κ t from
    greedy_log hq ht hr ?_)) (Nat.floor_le hs)
  simp only [Pi.div_apply,Function.comp_def,normalized] at he
  rw [show 2*(2+(trial κ t:ℝ)/t)/((alphabet γ t:ℝ)/t) =
    2*(2*t+(trial κ t:ℝ))/alphabet γ t by field_simp] at he
  exact he

theorem linear (hγ : 0 < γ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, 2 ≤ alphabet γ t ∧ ∀ [NeZero (alphabet γ t)],
      expansion (1+log (2/γ)-ε) t ≤ red .wt (alphabet γ t) 1 t ∧
      (regular (alphabet γ t) t:ℝ) ≤ expansion (1+log (4/γ)+ε) t ∧
      (regular (alphabet γ t) t:ℝ)-red .wt (alphabet γ t) 1 t ≤ (log 2+ε)*μ t := by
  filter_upwards [(alpha_top hγ).eventually (eventually_ge_atTop 2),
    linear_lower (κ := 1+log (2/γ)-ε) hγ (by linarith),
    linear_upper (κ := 1+log (4/γ)+ε) hγ (by linarith),
    linear_lower (κ := 1+log (2/γ)-ε/2) hγ (by linarith),
    linear_upper (κ := 1+log (4/γ)+ε/2) hγ (by linarith)] with t hq hl hu hl' hu'
  refine ⟨hq,?_⟩
  intro inst
  refine ⟨hl,hu,?_⟩
  have hg : log (4/γ) = log 2+log (2/γ) := by
    rw [← log_mul (by norm_num) (by positivity)];congr 1;ring
  have hh := @hl' inst
  have hg' := @hu' inst
  unfold expansion at hh hg'
  rw [hg] at hg'
  linarith


end InfoTheory.PaperProofs.LeeWeightFCLC.Joint
